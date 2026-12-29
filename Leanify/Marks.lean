import Leanify.Natural

/-!
# Names with marks

`x'`, `T'`, `x^*`, `T^-`, `x^{(1)}`, `a_+` and `\hat x` are names in most articles. In others the mark is an operation: `f'`
is the derivative of `f`, `a^*` the adjoint of `a`, `x^+` the positive part of `x`. The formula grammar reads the operation. This
module looks at the text to tell the two apart: a letter with a mark is a name where a sentence introduces it as one,

    Let $T'$ be a subset of $T$.      There is $x^*\in[0,1]$ such that …      Put $T^-\coloneqq T\setminus\{t\}$.

Such a name becomes one token of the reading (`Math.fusedName`), and everything after this pass treats it as a letter.

* The introduction counts from its sentence on: in a result, for the result and its proof; in the running
  text and in a definition, for the rest of the article.
* `f'` stays the derivative where the article gives `f` a signature (`$f\colon\mathbb{R}\to\mathbb{R}$`),
  names it with a word for a function (`a function $f$`), applies `f'` or `f` to an argument, or never
  introduces `f'`. `$f,f'\colon X\to Y$` introduces both letters, and `Let $f'\colon X'\to Y'$ be …` the letter with its mark, so `f'`
  is a name there; `If $f'\ge0$, then …` introduces nothing where `f` is a function.
* Every other mark stays an operation where the sentence says what it does to a letter: `Let $T^*$ be the adjoint of $T$`, `For
  $x\in\mathbb{R}$, let $x^+\coloneqq\max\{x,0\}$`. In the running text and in a definition this holds for every formula that
  defines the name with its letter, and for a letter of `For $a\in A$, …` before the name; a mark that is defined there with
  such a formula, also by its values (`For a copula $C$, we write $\hat C(u,v)\coloneqq u+v-1+C(1-u,1-v)$`), is an operation in the
  whole article.
* What a sentence says something of, it does not introduce: `For every $x\in A$, $x^*$ is positive`, `Then the point $x^*$ lies in $A$`.
* A sentence that binds such a name while the mark has a meaning for its letter in its scope is refused
  (`Compile.markGuard`), so the pass cannot turn a derivative or an adjoint into a new variable.
-/

namespace Leanify
open Flex Natural

namespace Marks

/-- The accents that are a mark: `\hat x` is a name or `\widehat` applied to `x`. The other accents (`Math.decorations`) always
make a name. -/
def hats : List Codes := [w!"hat", w!"widehat"]

/-- A name at the head of the tokens: its tokens, its name as a fused token has it (without the
backslash of a command), and what follows. -/
def atom : List PTok → Option (List PTok × Codes × List PTok)
  | [] => none
  | t :: r =>
    if !t.math then none else
    match t.tok with
    | .mvar c => some ([t], [c], r)
    | .cmd n =>
      if Math.greekNames.contains n then some ([t], n, r) else
      let accent : Bool := Math.decorations.contains n || hats.contains n
      if !Math.letterFonts.contains n && !accent then none else
      let n := if hats.contains n then w!"hat" else n
      -- (`\bar{\mathbf{x}}`)
      let inFont : Option (List PTok × Codes × List PTok) := match r with
        | o :: r' => if !accent || o.tok != .lbrace then none else match Math.fontLetter r' with
          | some (k, z :: rest) => if z.tok == .rbrace then some (t :: r.take (r.length - rest.length), n ++ [123] ++ k ++ [125], rest) else none
          | _ => none
        | [] => none
      if inFont.isSome then inFont else
      match r with
      | o :: x :: z :: r' =>
        if o.tok == .lbrace && z.tok == .rbrace then
          match x.tok with
          | .mvar c => some ([t, o, x, z], n ++ [123, c, 125], r')
          | .cmd g => if Math.greekNames.contains g && accent then some ([t, o, x, z], n ++ [123, 92] ++ g ++ [125], r') else none
          | _ => none
        else match o.tok with
          | .mvar c => some ([t, o], n ++ [123, c, 125], x :: z :: r')
          | .cmd g => if Math.greekNames.contains g && accent then some ([t, o], n ++ [123, 92] ++ g ++ [125], x :: z :: r') else none
          | _ => none
      | o :: r' => (match o.tok with
          | .mvar c => some ([t, o], n ++ [123, c, 125], r')
          | .cmd g => if Math.greekNames.contains g && accent then some ([t, o], n ++ [123, 92] ++ g ++ [125], r') else none
          | _ => none)
      | [] => none
    | _ => none

/-- The number of primes at the head of the tokens (`'`, `^\prime`, `^{\prime\prime}`), and what follows. -/
def primes (ts : List PTok) : Nat × List PTok :=
  let isP (t : PTok) : Bool := t.tok == .msym 39
  let isC (t : PTok) : Bool := t.tok == .cmd w!"prime"
  let k := (ts.takeWhile isP).length
  if k > 0 then (k, ts.drop k) else
  match ts with
  | h :: r =>
    if h.tok != .msym 94 then (0, ts) else
    (match r with
    | p :: r' =>
      if isC p then (1, r') else
      if p.tok != .lbrace then (0, ts) else
      let n := (r'.takeWhile isC).length
      (match r'.drop n with
      | z :: r'' => if n > 0 && z.tok == .rbrace then (n, r'') else (0, ts)
      | [] => (0, ts))
    | [] => (0, ts))
  | [] => (0, ts)

/-- The symbols that are marks of names: `x^\star`, `x^\dagger`. -/
def symbols : List Codes := [w!"star", w!"dagger", w!"ddagger", w!"circ", w!"sharp", w!"flat", w!"natural"]

/-- What a superscript or a subscript consists of, and what follows: one token or the tokens of a group. -/
def script : List PTok → List PTok × List PTok
  | [] => ([], [])
  | o :: r => if o.tok != .lbrace then ([o], r) else
    (r.takeWhile (·.tok != .rbrace), (r.dropWhile (·.tok != .rbrace)).drop 1)

/-- The mark at the head of the tokens, as the name has it, and what follows: primes; a star, a sign or a symbol above
(`^*`, `^{\ast}`, `^-`, `^\dagger`); a number in parentheses (`^{(1)}`); a sign below (`_+`). -/
def mark (ts : List PTok) : Codes × List PTok :=
  let (k, r) := primes ts
  if k > 0 then (List.replicate k 39, r) else
  match ts with
  | [] => ([], ts)
  | h :: r =>
    if h.tok != .msym 94 && h.tok != .msym 95 then ([], ts) else
    let (g, r') := script r
    -- (`x^-1`: an exponent whose braces are missing)
    let number : Bool := r'.head?.any fun t => match t.tok with | .mnum _ => true | _ => false
    match g with
    | [t] => match t.tok with
      | .msym c =>
        if (c == 43 || c == 45) && !number then ((if h.tok == .msym 94 then [94, c] else [95, c]), r') else
        if c == 42 && h.tok == .msym 94 then ([94, 42], r') else ([], ts)
      | .cmd n =>
        if h.tok != .msym 94 then ([], ts) else
        if n == w!"ast" then ([94, 42], r') else if symbols.contains n then ([94, 92] ++ n, r') else ([], ts)
      | _ => ([], ts)
    | o :: ds => match ds.getLast? with
      | some z =>
        let digits := ds.dropLast.filterMap fun t => match t.tok with | .mnum d => some (48 + d) | _ => none
        if h.tok == .msym 94 && o.tok == .msym 40 && z.tok == .msym 41 && !digits.isEmpty && digits.length + 2 == g.length then
          (w!"^{(" ++ digits ++ w!")}", r') else ([], ts)
      | none => ([], ts)
    | [] => ([], ts)

/-- The tokens with each marked name that `p` accepts as one token. A subscript before the mark comes after the name, as
TeX prints both: `x_0^*` is `x^*_0`. -/
def fuse (p : Codes → Bool) : Nat → List PTok → List PTok
  | 0, ts => ts
  | _ + 1, [] => []
  | f + 1, t :: r =>
    match atom (t :: r) with
    | some (own, nm, rest) =>
      let (m, rest') := mark rest
      if !m.isEmpty && p (nm ++ m) then { t with tok := .cmd (nm ++ m) } :: fuse p f rest' else
      let below : Option (List PTok × Codes × List PTok) := match rest with
        | u :: r1 =>
          if u.tok != .msym 95 || !m.isEmpty then none else
          let (g, r2) := script r1
          let (m, r3) := mark r2
          if g.isEmpty || m.isEmpty || m.head? == some 95 then none else some (rest.take (rest.length - r2.length), m, r3)
        | [] => none
      match below with
      | some (sub, m, r3) =>
        if p (nm ++ m) then { t with tok := .cmd (nm ++ m) } :: (sub ++ fuse p f r3) else own ++ fuse p f rest
      | none =>
        if nm.take 4 == w!"hat{" && p nm then { t with tok := .cmd nm } :: fuse p f rest else own ++ fuse p f rest
    | none => t :: fuse p f r

def isFused (t : PTok) : Bool := match t.tok with | .cmd n => Math.isMarked n | _ => false

/-- The letter of such a name, as `atom` names it: of a name with a hat, the letter below the hat. -/
def letterOf (n : Codes) : Codes :=
  let b := Math.markBase n
  if b.take 4 != w!"hat{" then b else
  match (b.drop 4).dropLast with
  | 92 :: g => g
  | c => c

/-- The mark of such a name: `^*`, `'`, `^-`; `hat` for a hat alone. -/
def markOf (n : Codes) : Codes := match n.drop (Math.markBase n).length with | [] => w!"hat" | m => m

def isPrimed (n : Codes) : Bool := n.getLast? == some 39

/-! ### Names with an index or an accent

`every $x\in A$ satisfies $x<x_0$, and $x_0>0$`: where the article has given `x_0` a meaning, it is another letter than the `x` of the phrase, and the
second statement says nothing of `x`. The name becomes one token (`Math.isOwnName`), which the formula parser reads like the name itself. -/

/-- The key of a name that `atom` has found (`x`, `\gamma`, `\bar{x}`), and its letter. -/
def atomKeys (own : List PTok) (nm : Codes) : Codes × Codes :=
  (if nm.length == 1 then nm else 92 :: nm,
    (own.findSome? fun t => match t.tok with | .mvar c => some [c] | .cmd n => if Math.greekNames.contains n then some (92 :: n) else none | _ => none).getD [])

/-- The index of a name as its key has it: a number or one letter (`n_1` too, where it is one sign). -/
def indexKey (g : List PTok) : Option Codes :=
  let digits := g.filterMap fun t => match t.tok with | .mnum d => some (48 + d) | _ => none
  if !g.isEmpty && digits.length == g.length then some digits else match g with
    | [t] => (match t.tok with
      | .mvar c => some [c]
      | .cmd n => if Math.greekNames.contains n then some (92 :: n) else if Math.isOwnName n then some (Math.cmdKey n) else none
      | _ => none)
    | _ => none

/-- The names at the head of the tokens: a letter, and after it an index. The tokens of the letter, its key, the letter itself, the key with the index, and
what follows the letter and the index. -/
def named (ts : List PTok) : Option (List PTok × Codes × Codes × Option Codes × List PTok × List PTok) := do
  let (own, nm, rest) ← atom ts
  let (k, letter) := atomKeys own nm
  match rest with
  | u :: r1 =>
    if u.tok != .msym 95 then some (own, k, letter, none, rest, rest) else
    let (g, r2) := script r1
    some (own, k, letter, (indexKey g).map (k ++ [95] ++ ·), rest, r2)
  | [] => some (own, k, letter, none, rest, rest)

/-- The names with an index or an accent that a formula introduces, each with its letter: `x_0` of `x_0\in A`, `x_1` and `x_2` of `x_1,x_2>0`. -/
def introducedNames : Nat → List PTok → List (Codes × Codes)
  | 0, _ => []
  | f + 1, ts => match named ts with
    | some (own, k, letter, key, rest, r) =>
      let (nm?, r) := match key with | some i => (some (i, letter), r) | none => (if own.length > 1 then some (k, letter) else none, rest)
      (match r with
      | [] => nm?.toList
      | t :: r' => if isRelTok t.tok then nm?.toList else if t.tok == .msym 44 then nm?.toList ++ introducedNames f r' else [])
    | none => []

/-- The letter behind a command for a font that makes no letter of it and has no braces, `N` of `\mathbb N_0`, and what follows it. -/
def fontArgument (t : PTok) (r : List PTok) : Option (PTok × List PTok) := match t.tok, r with
  | .cmd n, x :: r' => if Math.wFonts.contains n && (match x.tok with | .mvar _ => true | _ => false) then some (x, r') else none
  | _, _ => none

/-- The tokens of a sentence with each name of the article that has an index or an accent (`names`) as one token, also with those that a phrase of the
sentence introduces beside the letter alone (`there is $x_0\in A$ such that every $x\in A$ …`), and so with the letter of each family in front of its index
(`heads`) where the sentence has the same letter alone. `beside`: the letters of such sequences that are numbers in force, whether the sentence writes the number or not. -/
def ownNames (names heads : List Codes) (ts : List PTok) (beside : List Codes := []) : List PTok :=
  -- (the letters that stand alone: `x`, not the `x` of `x_0` or of `\bar x`)
  let rec alone : Nat → List PTok → List Codes
    | 0, _ | _, [] => []
    | f + 1, t :: r => match atom (t :: r) with
      | some (own, nm, rest) => (if own.length == 1 && !rest.head?.any (·.tok == .msym 95) then [(atomKeys own nm).1] else []) ++ alone f rest
      | none => alone f r
  let bare := (alone (ts.length + 1) ts).eraseDups
  let names := names ++ if bare.isEmpty then [] else
    -- (not of a list: `Let $x_1,\dots,x_n$ be real numbers with $x_i\le x$.`)
    (phraseFormulas (items ts)).flatMap fun q => if q.1.any fun t => match t.tok with | .cmd n => Math.wDots.contains n | _ => false then [] else
      ((introducedNames q.1.length (bodyOf q.1)).filter (bare.contains ·.2)).map (·.1)
  let rec go : Nat → List PTok → List PTok
    | 0, ts => ts
    | _, [] => []
    | f + 1, t :: r =>
      -- (`f^x_0`: the index belongs to `f`)
      if t.tok == .msym 94 || t.tok == .msym 95 then (match r with | x :: r' => if x.tok == .lbrace then t :: go f r else t :: x :: go f r' | [] => [t]) else
      match named (t :: r) with
      | some (own, k, letter, key, rest, r') =>
        if key.any names.contains then { t with tok := .cmd ([64, 58] ++ key.getD []) } :: go f r' else
        if own.length > 1 && names.contains k then { t with tok := .cmd ([64, 58] ++ k) } :: go f rest else
        if ((bare.contains letter && heads.contains k) || beside.contains k) && rest.head?.any (·.tok == .msym 95) then { t with tok := .cmd ([64, 59] ++ k) } :: go f rest
        else own ++ go f rest
      -- (`\mathbb N_0`: the letter belongs to the font)
      | none => match fontArgument t r with
        | some (x, r') => t :: x :: go f r'
        | none => t :: go f r
  go (ts.length + 1) ts

/-- The tokens with each name whose index begins with a zero as one token (`Math.isOwnName`): `p_{00}` and `p_{01}` of a table with two rows and two columns. The formula parser would take the index
`01` for the number `1`, and `p_{01}` for `p_1`. -/
def zeroIndices (ts : List PTok) : List PTok :=
  let digit (t : PTok) : Option Nat := match t.tok with | .mnum d => some (48 + d) | _ => none
  let rec found : List PTok → Bool
    | u :: o :: z :: d :: r => (u.tok == .msym 95 && o.tok == .lbrace && z.tok == .mnum 0 && (digit d).isSome) || found (o :: z :: d :: r)
    | _ => false
  let rec go : Nat → List PTok → List PTok
    | 0, ts => ts
    | _, [] => []
    | f + 1, t :: r => match atom (t :: r) with
      | some (own, nm, u :: r1) =>
        let (g, r2) := script r1
        let digits := g.filterMap digit
        if u.tok == .msym 95 && g.length > 1 && digits.length == g.length && digits.head? == some 48 then
          { t with tok := .cmd ([64, 58] ++ (atomKeys own nm).1 ++ [95, 123] ++ digits ++ [125]) } :: go f r2
        else own ++ go f (u :: r1)
      | some (own, _, []) => own
      | none => t :: go f r
  if found ts then go (ts.length + 1) ts else ts

/-- Whether a sentence has a mark in a formula. -/
def hasMark : List PTok → Bool
  | [] => false
  | t :: r =>
    (t.math && (match t.tok with
      | .msym c => c == 39 || ((c == 94 || c == 95) && !(mark (t :: r)).1.isEmpty)
      | .cmd n => n == w!"prime" || hats.contains n
      | _ => false)) || hasMark r

/-! ### What a sentence introduces -/

/-- Words after which a formula begins with the names of new objects. -/
def introducers : List Codes := [w!"let", w!"fix", w!"take", w!"choose", w!"pick", w!"consider", w!"given", w!"every", w!"all",
  w!"each", w!"any", w!"some", w!"exists", w!"exist", w!"put", w!"set", w!"define", w!"write", w!"for", w!"distinct", w!"two"]

/-- Words after which a formula says something about objects of the text, or that are no noun for the names after them. -/
def mentions : List Codes := [w!"of", w!"at", w!"in", w!"on", w!"to", w!"by", w!"with", w!"from", w!"or", w!"is", w!"are", w!"be",
  w!"was", w!"that", w!"then", w!"if", w!"when", w!"as", w!"than", w!"so", w!"hence", w!"thus", w!"since", w!"because", w!"over", w!"under",
  w!"into", w!"onto", w!"equals", w!"has", w!"have", w!"gives", w!"satisfies", w!"satisfy", w!"holds", w!"implies", w!"yields", w!"whenever", w!"unless",
  w!"not", w!"between", w!"through", w!"via", w!"along", w!"after", w!"before", w!"until", w!"while", w!"also", w!"only", w!"both",
  w!"either", w!"neither", w!"but", w!"whether", w!"which", w!"whose", w!"where", w!"suppose", w!"assume", w!"we", w!"it", w!"derivative",
  w!"derivatives", w!"slope", w!"contains", w!"contain", w!"divides", w!"exceeds", w!"therefore", w!"here", w!"likewise", w!"nor"]

/-- Words for functions: the letter that they name has a derivative. -/
def functionWords : List Codes := [w!"function", w!"functions", w!"map", w!"maps", w!"mapping", w!"mappings", w!"polynomial", w!"polynomials",
  w!"curve", w!"curves", w!"functional", w!"differentiable", w!"smooth", w!"series", w!"density", w!"densities", w!"distribution",
  w!"generator", w!"copula", w!"copulas"]

/-- Whether nothing follows a name but a subscript: `x'_1`, not `D^+_h f(x)`. -/
def endsName (r : List PTok) : Bool := match r with
  | [] => true
  | u :: r1 => u.tok == .msym 95 && !r1.isEmpty && (script r1).2.isEmpty

/-- The names of `$x,x'$`, `$(X',d')$`, `$x'_1,\dots,x'_n$`: the parts between commas, each one name (with a
subscript at most). -/
def namesOf (ts : List PTok) : Option (List PTok) :=
  let ts := match ts.head?, ts.getLast? with
    | some o, some z => if ts.length > 2 && o.tok == .msym 40 && z.tok == .msym 41 then dropLast (ts.drop 1) else ts
    | _, _ => ts
  let rec go : Nat → List PTok → Option (List PTok)
    | 0, _ => none
    | f + 1, ts =>
      let (x, more) := match splitTop (· == .msym 44) ts with
        | some (x, _, more) => (x, some more)
        | none => (ts, none)
      let own : Option (List PTok) :=
        if isDots x then some [] else
        match x with
        | t :: r => if isFused t then (if endsName r then some [t] else none) else
          (match atom x with
          | some (_, _, r) => if endsName r then some [] else none
          | none => none)
        | [] => none
      match own, more with
      | some ns, some more => (go f more).map (ns ++ ·)
      | some ns, none => some ns
      | none, _ => none
  go (ts.length + 1) ts

/-- Whether a token separates the names at the head of a formula from what the formula says of them. -/
def saysOf (t : Tok) : Bool := isRelTok t || t == .msym 58 || t == .cmd w!"colon"

/-- The marked names that the formula introduces, if it stands where one introduces objects: before the first relation
(`$x'\in X$`, `$G'=(V',E')$`), or between two bounds (`$0<x'<1$`). -/
def headNames (ts : List PTok) : List PTok :=
  match splitTop saysOf (bodyOf ts) with
  | none => (namesOf (bodyOf ts)).getD []
  | some (l, e, r) =>
    match namesOf l with
    | some ns =>
      -- (the parts of a tuple)
      ns ++ (if !ns.isEmpty && (e.tok == .msym 61 || isDefSign e) && r.head?.any (·.tok == .msym 40) then (namesOf r).getD [] else [])
    | none =>
      if !isBound e.tok then [] else
      match splitTop saysOf r with
      | some (m, _, _) => if m.length == 1 then m.filter isFused else []
      | none => []

/-- The names that the definitions of a formula introduce: `$x'\coloneqq x+1$`. -/
def definedNames : Nat → List PTok → List PTok
  | 0, _ => []
  | f + 1, ts => match splitTop (· == .cmd w!"coloneqq") ts with
    | none => []
    | some (l, _, r) => (l.getLast?.toList.filter fun t => isFused t && (l.length == 1 || (l.dropLast.getLast?.any fun p => [Tok.msym 44, .cmd w!"quad", .cmd w!"qquad"].contains p.tok))) ++ definedNames f r

/-- A marked name that a sentence introduces: the formulas before it, each with the word before it, and whether the sentence defines it (`$x'\coloneqq x+1$`,
`We write $x^+$ for …`, `Let $x^+$ denote …`). -/
structure Intro where
  name : Codes
  before : List (Codes × List PTok)
  defined : Bool
  /-- `If $x^*\in X$ is a fixed point of $f$, then …`: the sentence introduces the letters that the text has not introduced. -/
  supposed : Bool := false

/-- The marked names that a sentence introduces; its tokens have them fused already. -/
def introduced (ts : List PTok) : List Intro :=
  let intro (bef : List (Codes × List PTok)) (d : Bool) (l : List PTok) : List Intro := l.filterMap fun t => match t.tok with
    | .cmd n => some { name := n, before := bef, defined := d }
    | _ => none
  -- (`…, $x^*$ is positive`, `the point $x^*$ lies in $A$`: the subject of a statement, unless `let` stands before it)
  let subject (ws : List Codes) (r : Items) : Bool :=
    (ws.isEmpty || (ws.contains w!"the" && !ws.contains w!"let")) && r.head?.any fun i => i.isIn verbWords
  let rec go : Items → List Codes → Bool → List (Codes × List PTok) → List Intro
    | [], _, _, _ => []
    -- (`ws`: the words since the last formula, the last one first; `q`: that formula introduced objects)
    | .wd w _ :: r, ws, q, bef => go r (w :: ws) q bef
    | .ot t :: r, ws, q, bef => if t.tok == .punct 44 || t.tok == .punct 45 then go r ws q bef else go r [] false bef
    | .mt m :: r, ws, q, bef =>
      let here : Bool := !subject ws r && match ws with
        | [] => q
        | w :: before =>
          if w == w!"and" && before.isEmpty then q
          else if w == w!"by" then before.head?.any [w!"denote", w!"denoted"].contains
          else if [w!"is", w!"are"].contains w then before.head? == some w!"there"
          else introducers.contains w || !(mentions.contains w || w == w!"and")
      -- (`a $C^*$-algebra`, `a $W^*$ algebra`: a part of a noun)
      let part : Bool := r.head?.any fun i => match i with
        | .ot t => t.tok == .punct 45
        | .wd w _ => [w!"algebra", w!"algebras"].contains w
        | .mt _ => false
      let supposed : Bool := !here && (ws.head?.any [w!"if", w!"when", w!"whenever", w!"suppose", w!"assume"].contains ||
        (ws.head? == some w!"that" && (ws.drop 1).head?.any [w!"suppose", w!"assume"].contains))
      let defines : Bool := ws.head?.any [w!"write", w!"by"].contains || r.head?.any fun i => match i with
        | .wd w _ => [w!"denote", w!"denotes", w!"stand", w!"stands"].contains w
        | _ => false
      (if part then [] else if here then intro bef defines (headNames m)
        else if supposed then (intro bef false (headNames m)).map fun n => { n with supposed := true } else []) ++ intro bef true (definedNames (m.length + 1) (bodyOf m)) ++
        go r [] here ((ws.headD [], bodyOf m) :: bef)
  go (items ts) [] false []

/-! ### Which letters are functions -/

/-- What the article says about its letters: those with a signature, a word for a function or a derivative at an
argument; those applied to an argument; those introduced as an element, a number or a set; and those introduced together with
their marked name (`$x,x'\in X$`). -/
structure Use where
  function : List Codes := []
  applied : List Codes := []
  element : List Codes := []
  together : List Codes := []

/-- The letters before the first relation of the body of a formula, as `atom` names them; a marked name that is one token is
none of them. -/
def lettersOf (ts : List PTok) : List Codes :=
  let l := match splitTop saysOf ts with | some (l, _, _) => l | none => ts
  let rec go : Nat → List PTok → List Codes
    | 0, _ => []
    | f + 1, ts => match atom ts with
      | some (_, nm, r) => nm :: (match splitTop (· == .msym 44) r with | some (_, _, more) => go f more | none => [])
      | none => (match ts with | t :: r => if isDots [t] || t.tok == .msym 44 || isFused t then go f r else [] | [] => [])
  go (l.length + 1) l

def letters (ts : List PTok) : List Codes := lettersOf (bodyOf ts)

/-- Whether a formula is a signature whose domain is neither a set of numbers nor an interval (`$f'\colon X'\to Y'$`): a function
that is no derivative. -/
def ownSignature (b : List PTok) : Bool :=
  match splitTop saysOf b with
  | some (_, e, r) => (e.tok == .msym 58 || e.tok == .cmd w!"colon") &&
    (match splitTop (fun t => t == .cmd w!"to" || t == .cmd w!"rightarrow") r with
      | some (d, _, _) => !d.isEmpty && d.all fun t => ![Tok.cmd w!"mathbb", .msym 91, .msym 40].contains t.tok
      | none => false)
  | none => false

/-- The uses of the letters in one formula of the article (`fused`: with every marked name as one token). -/
def useIn (raw fused : List PTok) (before after : List Codes) (u : Use) : Use :=
  let b := bodyOf raw
  let ls := letters raw
  let says := (splitTop saysOf b).map fun (_, e, r) => (e.tok, r)
  let sig : Bool := says.any fun (e, r) => (e == .msym 58 || e == .cmd w!"colon") && r.any fun t => t.tok == .cmd w!"to" || t.tok == .cmd w!"rightarrow"
  -- (`a function $f$`, `Let $f$ be a differentiable function`; not `$t$ is on the curve`)
  let said : List Codes := if after.head?.any [w!"be", w!"is", w!"are"].contains then (after.drop 1).takeWhile fun w => !mentions.contains w else []
  let named : Bool := before.head?.any functionWords.contains || said.any functionWords.contains
  -- (an element of a set with a name of one letter, a number, a set: no space of functions)
  let plainSet (r : List PTok) : Bool := match r with
    | [_] => true
    | t :: _ => t.tok == .msym 91 || t.tok == .msym 40 || t.tok == .csym 123 || t.tok == .cmd w!"mathbb"
    | [] => false
  let element : Bool := says.any fun (e, r) => (e == .cmd w!"in" && plainSet r) || isBound e || [Tok.cmd w!"subseteq", .cmd w!"subset", .cmd w!"subsetneq"].contains e
  let primed := (headNames fused).filterMap fun t => match t.tok with | .cmd n => some (letterOf n) | _ => none
  -- (`f(x)`, `f'(x)`)
  let rec calls : Nat → List PTok → List Codes × List Codes
    | 0, _ => ([], [])
    | _ + 1, [] => ([], [])
    | f + 1, t :: r => match atom (t :: r) with
      | some (_, nm, rest) =>
        let (k, rest') := primes rest
        let (a, d) := calls f rest'
        if rest'.head?.any (·.tok == .msym 40) then (if k > 0 then (a, nm :: d) else (nm :: a, d)) else (a, d)
      | none => calls f r
  let (applied, derived) := calls (b.length + 1) b
  -- (`Let $V'$ be a finite set`, `$V'\subseteq V$`, `$V'\coloneqq V\setminus\{x\}$`: an object, and no derivative)
  let object : Bool := (after.head? == some w!"be" && (after.drop 1).head?.any [w!"a", w!"an", w!"the"].contains && !said.any functionWords.contains) ||
    says.any fun (e, _) => [Tok.cmd w!"subseteq", .cmd w!"subset", .cmd w!"subsetneq"].contains e
  let defined : List Codes := (definedNames (fused.length + 1) (bodyOf fused)).filterMap fun t => match t.tok with | .cmd n => some (letterOf n) | _ => none
  { function := ((if sig || named then ls.filter fun x => !primed.contains x else []) ++ derived ++ u.function).eraseDups
    applied := (applied ++ u.applied).eraseDups
    element := ((if element then ls else []) ++ u.element).eraseDups
    together := ((if ownSignature b || object then primed else (letters fused).filter primed.contains) ++ defined ++ u.together).eraseDups }

/-- The uses of the letters in a sentence. -/
def useOf (ts : List PTok) (u : Use) : Use :=
  let rec go : Items → List Codes → Use → Use
    | [], _, u => u
    | .wd w _ :: r, ws, u => go r (w :: ws) u
    | .ot _ :: r, _, u => go r [] u
    | .mt m :: r, ws, u =>
      let after := (r.takeWhile fun i => match i with | .wd _ _ => true | _ => false).map (·.key)
      go r [] (useIn m (fuse (fun _ => true) (m.length + 1) m) ws after u)
  go (items ts) [] u

/-- Whether the letter is a function somewhere in the article. -/
def Use.isFunction (u : Use) (x : Codes) : Bool := u.function.contains x || (u.applied.contains x && !u.element.contains x)

/-- Whether the letter may have a name with primes: it is no function of the article, or stands beside that name (`$f,f'\colon X\to
Y$`), or the name has a signature of its own (`ownSignature`), or it is introduced as an object that is no function (`Let $V'$ be a finite set`,
`$V'\subseteq V$`). -/
def Use.free (u : Use) (x : Codes) : Bool := u.together.contains x || !u.isFunction x

/-! ### Marks other than primes -/

/-- Whether the letter stands in the formula without a mark; its marked names are fused. -/
def alone (x : Codes) : Nat → List PTok → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | f + 1, t :: r => match atom (t :: r) with
    | some (_, nm, rest) => letterOf nm == x || alone x f rest
    | none => alone x f r

/-- The formulas of a sentence, each with the word before it. -/
def formulas (ts : List PTok) : List (Codes × List PTok) :=
  let rec go : Items → Codes → List (Codes × List PTok)
    | [], _ => []
    | .wd w _ :: r, _ => go r w
    | .ot _ :: r, w => go r w
    | .mt m :: r, w => (w, bodyOf m) :: go r []
  go (items ts) []

/-- The positions of the formulas behind the noun `set`, `the set $S$ is finite`: an article or a word like it stands in front of it. (Not the verb, `and set $S=\{1\}$`.) -/
def nounSets (ts : List PTok) : List Nat :=
  let is := items ts
  (List.range is.length).filterMap fun k => match (is[k]? : Option Item), (is[k + 1]? : Option Item) with
    | some (.wd w _), some (.mt m) =>
      let before := (is.take k).reverse.takeWhile fun i => match i with | .wd _ _ => true | .ot p => p.tok == .punct 45 | .mt _ => false
      if w == w!"set" && (before.take 4).any (·.isIn [w!"the", w!"a", w!"an", w!"this", w!"that", w!"every", w!"each", w!"any", w!"some", w!"no"]) then (bodyOf m).head?.map (·.pos) else none
    | _, _ => none

/-- `introducedLetters` without the formulas at the positions `but`. -/
def introducedBut (but : List Nat) (ts : List PTok) : List Codes :=
  (formulas ts).flatMap fun (w, m) =>
    if introducers.contains w && !(m.head?.any fun t => but.contains t.pos) && (splitTop (fun t => t == .cmd w!"coloneqq") m).isNone then lettersOf m else []

/-- The letters that a sentence introduces, by the rules for marked names: `For $x\in\mathbb{R}$`, `Let $a\in A$`. -/
def introducedLetters (ts : List PTok) : List Codes := introducedBut [] ts

/-- The symbols before the first relation of the body of a formula (`lettersOf`), each with its subscript: a numeral (`some`), or another one
(`some []`, `a_n` and `a_{n+1}`). -/
def symbolsOf (ts : List PTok) : List (Codes × Option Codes) :=
  let l := match splitTop saysOf ts with | some (l, _, _) => l | none => ts
  let digits (r : List PTok) : Codes := (r.takeWhile fun t => t.tok != .rbrace).flatMap fun t => match t.tok with
    | .mnum n => (Nat.toDigits 10 n).map Char.toNat
    | _ => [0]
  let sub (r : List PTok) : Option Codes := match r with
    | u :: o :: r' => if u.tok != .msym 95 then none else
      let ds := if o.tok == .lbrace then digits r' else digits [o]
      some (if ds.contains 0 then [] else ds)
    | _ => none
  let rec go : Nat → List PTok → List (Codes × Option Codes)
    | 0, _ => []
    | f + 1, ts => match atom ts with
      | some (_, nm, r) => (if nm.length > 1 then 92 :: nm else nm, sub r) ::
        (match splitTop (· == .msym 44) r with | some (_, _, more) => go f more | none => [])
      | none => (match ts with | t :: r => if isDots [t] || t.tok == .msym 44 || isFused t then go f r else [] | [] => [])
  go (l.length + 1) l

/-- Whether a sentence with `let`, `set`, `define` gives the symbol `key` a meaning: `a` and `S` in `Let $a=1$ and $S=\{1,2\}$.`, `a_1` in
`Let $a_1=3$.`, and each of `a_1`, `a_2`, … in `Define $a_n=n+1$ for $n\ge1$.` and `Define $(a_n)$ by $a_1=1$ and $a_{n+1}=2a_n$ for
$n\ge1$.` Not the noun, `the set $S$ is finite`. -/
def givesMeaning (ts : List PTok) (key : Codes) : Bool :=
  let words : List Codes := [w!"let", w!"fix", w!"take", w!"choose", w!"pick", w!"put", w!"set", w!"define", w!"write"]
  let nouns : List Nat := nounSets ts
  let given : List (Codes × Option Codes) := ((formulas ts).foldl (fun (on, out) (w, m) =>
    let equation : Bool := m.any fun t => t.tok == .msym 61 || isDefSign t
    let noun : Bool := !equation && m.head?.any fun t => nouns.contains t.pos
    let on := (words.contains w && !noun) || (on && (w.isEmpty || w == w!"and" || (w == w!"by" && equation)))
    (on, if on then out ++ symbolsOf m else out)) (false, [])).2
  given.any fun (x, s) => key == x || match s with
    | some [] => key.take (x.length + 1) == x ++ [95] && key.length > x.length + 1 && (key.drop (x.length + 1)).all fun c => 48 ≤ c && c ≤ 57
    | some ds => key == x ++ [95] ++ ds
    | none => false

/-! ### Sets of numbers -/

def joinNon : List Codes → List Codes
  | a :: b :: r => if a == w!"non" then (a ++ b) :: joinNon r else a :: joinNon (b :: r)
  | l => l

/-- The words of a description that say something, `real numbers` of `the set of all real numbers`. A formula is `[0]`, and `$0$` and `$1$` are `zero` and `one`. -/
def plainWords (what : Items) : List Codes :=
  let fill : List Codes := [w!"the", w!"a", w!"an", w!"usual", w!"standard", w!"ordinary", w!"classical", w!"well", w!"known", w!"set", w!"sets", w!"field", w!"ring",
    w!"group", w!"semiring", w!"monoid", w!"additive", w!"multiplicative", w!"collection", w!"of", w!"all", w!"always", w!"as", w!"usually", w!"simply", w!"its"]
  let word (i : Item) : Codes := match i with
    | .mt ts =>
      let b : List Tok := (bodyOf ts).map (·.tok)
      if b == [Tok.mnum 0] then w!"zero" else if b == [Tok.mnum 1] then w!"one" else [0]
    | i => if i.key == w!"0" then w!"zero" else if i.key == w!"1" then w!"one" else i.key.map fun c => if c == 8217 then 39 else c
  (joinNon ((what.map word).filter fun k => k != [45])).filter fun k => !fill.contains k

/-- The sets of numbers that a description names. -/
inductive NumberSet where
  | natural | positive | integers | rationals | reals | positiveReals | nonnegativeReals | complex
  deriving DecidableEq, Inhabited, Repr

/-- A formula without its delimiters, or a part of one, which has none. -/
def inside (ts : List PTok) : List PTok := if ts.head?.any (·.tok == .mopen) then bodyOf ts else ts

/-- The numbers of a set from a bound on: `\ge1` of `\mathbb{Z}_{\ge1}`, `>0` of `\{x\in\mathbb{R}:x>0\}`. `set`: the letter of the set. No bound `\ge0` for `\mathbb{N}`, which has the
`0` in some articles and not in others. -/
def boundedSet (set : Nat) (bound : List Tok) : Option NumberSet := match bound with
  | [.msym 62, .mnum 0] => if set == 82 then some .positiveReals else if set == 78 || set == 90 then some .positive else none
  | [.cmd c, .mnum n] =>
    if [w!"ge", w!"geq", w!"geqslant"].contains c then
      (if n == 0 then (if set == 82 then some .nonnegativeReals else if set == 90 then some .natural else none)
        else if n == 1 && (set == 78 || set == 90) then some .positive else none)
    else if [w!"ne", w!"neq"].contains c && n == 0 && set == 78 then some .positive else none
  | _ => none

/-- The set of numbers that a formula writes out, the same whether `\mathbb{N}` has the `0` or not: `\{0,1,2,\dots\}`, `\{1,2,\dots\}`, `(0,\infty)`, `[0,\infty)`, `\mathbb{N}\cup\{0\}`,
`\mathbb{N}\setminus\{0\}`, `\mathbb{Z}_{\ge1}`, `\{n\in\mathbb{Z}:n\ge1\}`. -/
def numberSetValue (ts : List PTok) : Option NumberSet :=
  let one (ts : List PTok) : Option NumberSet :=
    let ks : List Tok := (ts.filter fun t => t.tok != .cmd w!"left" && t.tok != .cmd w!"right" && t.tok != .lbrace && t.tok != .rbrace).map (·.tok)
    let listed (r : List Tok) : Bool := r.getLast? == some (.csym 125) && r.dropLast.any (fun t => Math.wDots.any (t == .cmd ·)) &&
      r.dropLast.all fun t => match t with
        | .mnum _ => true
        | t => t == .msym 44 || Math.wDots.any (t == .cmd ·)
    let such : List Tok := [.msym 58, .msym 124, .cmd w!"colon", .cmd w!"mid", .cmd w!"@suchthat"]
    match ks with
    | .csym 123 :: .mnum 0 :: .msym 44 :: .mnum 1 :: r => if listed r then some .natural else none
    | .csym 123 :: .mnum 1 :: .msym 44 :: .mnum 2 :: r => if listed r then some .positive else none
    | [.csym 123, .mnum 0, .csym 125, .cmd u, .cmd f, .mvar 78] => if u == w!"cup" && f == w!"mathbb" then some .natural else none
    | .csym 123 :: .mvar v :: .cmd i :: .cmd f :: .mvar c :: t :: .mvar w :: r =>
      if i == w!"in" && f == w!"mathbb" && v == w && such.contains t && r.getLast? == some (.csym 125) then boundedSet c r.dropLast else none
    | [.msym 40, .mnum 0, .msym 44, .cmd c, .msym 41] | [.msym 93, .mnum 0, .msym 44, .cmd c, .msym 91] => if c == w!"infty" then some .positiveReals else none
    | [.msym 91, .mnum 0, .msym 44, .cmd c, .msym 41] | [.msym 91, .mnum 0, .msym 44, .cmd c, .msym 91] => if c == w!"infty" then some .nonnegativeReals else none
    | [.msym 40, .msym 45, .cmd c, .msym 44, .cmd e, .msym 41] => if c == w!"infty" && e == w!"infty" then some .reals else none
    | .cmd f :: .mvar c :: r =>
      if f != w!"mathbb" then none else
      let r : List Tok := if c == 78 && r.take 2 == [.msym 95, .mnum 0] then r.drop 2 else r
      (match r with
      | [.cmd u, .csym 123, .mnum 0, .csym 125] => if c != 78 then none else if u == w!"cup" then some .natural else if u == w!"setminus" then some .positive else none
      | .msym 95 :: r => boundedSet c r
      | _ => none)
    | _ => none
  -- (`\mathbb{Z}_{>0}=\{1,2,\dots\}`: twice the same)
  match (partsTop (·.tok == .msym 61) 0 [] ts).map one with
  | k :: r => if r.all (· == k) then k else none
  | [] => none

/-- The set of numbers that a description names, if it says nothing else: `the set of positive integers`. -/
def numberSetOf (what : Items) : Option NumberSet :=
  let ws := (plainWords what).filter fun w => w != w!"number" && w != [44] && w != w!"consisting" && w != w!"strictly"
  let zeros : List (List Codes) := [ph!"including zero", ph!"with zero", ph!"including zero element", ph!"containing zero", ph!"starting at zero", ph!"starting from zero",
    ph!"starting with zero"]
  let ones : List (List Codes) := [ph!"without zero", ph!"excluding zero", ph!"not including zero", ph!"starting at one", ph!"starting from one", ph!"starting with one"]
  let naturals : List (List Codes) := [ph!"natural numbers", ph!"naturals"]
  let value : Option NumberSet := what.findSome? fun i => match i with | .mt ts => numberSetValue (inside ts) | _ => none
  let named (ws : List Codes) : Option NumberSet :=
  if [ph!"nonnegative integers", ph!"nonnegative integer numbers", ph!"nonnegative natural numbers"].contains ws then some .natural
  else if [ph!"positive integers", ph!"positive integer numbers", ph!"positive natural numbers", ph!"nonzero natural numbers", ph!"positive naturals"].contains ws then some .positive
  else if naturals.contains ws then some .natural
  else if naturals.any fun n => zeros.any fun z => ws == n ++ z then some .natural
  else if naturals.any fun n => ones.any fun z => ws == n ++ z then some .positive
  else if [ph!"integers", ph!"integer numbers"].contains ws then some .integers
  else if [ph!"rational numbers", ph!"rationals"].contains ws then some .rationals
  else if [ph!"real numbers", ph!"reals", ph!"real line"].contains ws then some .reals
  else if [ph!"complex numbers", ph!"complex plane"].contains ws then some .complex
  else if [ph!"positive real numbers", ph!"positive reals", ph!"positive numbers"].contains ws then some .positiveReals
  else if [ph!"nonnegative real numbers", ph!"nonnegative reals", ph!"nonnegative numbers"].contains ws then some .nonnegativeReals
  else none
  (named ws).orElse fun _ => match value with
    -- (`the natural numbers $\{1,2,\dots\}$`; `let $\mathbb{N}=\{0,1,2,\dots\}$ be the set of nonnegative integers`: the formula and the words say the same)
    | some v => if ws == [[0]] || ((naturals ++ [ph!"positive integers"]).any fun n => ws == n ++ [[0]] && (v == .natural || v == .positive)) ||
        named (ws.filter (· != [0])) == some v then some v else none
    | none => none

/-- A symbol for a set of numbers with a fixed meaning, and that meaning: `\mathbb{N}` contains `0`. -/
def numberSymbol (ts : List PTok) : Option (Codes × NumberSet) :=
  let ks : List Tok := (ts.filter fun t => t.tok != .lbrace && t.tok != .rbrace).map (·.tok)
  match ks with
  | .cmd f :: .mvar c :: r =>
    if f != w!"mathbb" then none else
    match c, r with
    | 78, [] => some (w!"\\mathbb{N}", .natural)
    | 78, [.msym 95, .mnum 0] => some (w!"\\mathbb{N}_0", .natural)
    | 90, [] => some (w!"\\mathbb{Z}", .integers)
    | 81, [] => some (w!"\\mathbb{Q}", .rationals)
    | 82, [] => some (w!"\\mathbb{R}", .reals)
    | 67, [] => some (w!"\\mathbb{C}", .complex)
    | 82, [.msym 95, .msym 43] => some (w!"\\mathbb{R}_+", .nonnegativeReals)
    | 82, [.msym 95, .msym 62, .mnum 0] => some (w!"\\mathbb{R}_{>0}", .positiveReals)
    | 82, [.msym 95, .cmd g, .mnum 0] => if [w!"ge", w!"geq", w!"geqslant"].contains g then some (w!"\\mathbb{R}_{\\ge0}", .nonnegativeReals) else none
    | _, _ => none
  | _ => none

/-- The symbols for sets of numbers in the formulas of a sentence, as `numberSymbol` names them. -/
def numberSymbolsIn : Nat → List PTok → List Codes
  | 0, _ => []
  | _, [] => []
  | f + 1, t :: r =>
    if t.tok != .cmd w!"mathbb" then numberSymbolsIn f r else
    match takeGroup r with
    | none => []
    | some (g, r1) =>
      let below : List PTok := match r1 with
        | u :: r2 => if u.tok == .msym 95 then u :: ((takeGroup r2).map (·.1)).getD [] else []
        | [] => []
      let k := (numberSymbol (t :: g ++ below)).orElse fun _ => if below.isEmpty then none else numberSymbol (t :: g)
      (k.map (·.1)).toList ++ numberSymbolsIn f r1

/-- Whether an article may give a symbol for a set of numbers another meaning than it has here: `\mathbb{N}` with or without `0`, `\mathbb{R}_+` too. -/
def varies (key : Codes) : Bool := [w!"\\mathbb{N}", w!"\\mathbb{N}_0", w!"\\mathbb{R}_+"].contains key

/-- Whether pieces describe a set with words, with the signs that every reader knows and with one letter of their own for its elements: `$\{n\in\mathbb{Z}:n\ge2\}$`, `the set of all
integers $n$ with $n\ge1$`. Not `$A\cup B$`, not `the set of the values of $f$`, and nothing with the symbol `key`. -/
def isWrittenOut (key : Codes) (what : Items) : Bool :=
  let rec letters : List Tok → List Tok
    | [] => []
    | .cmd f :: .mvar c :: r => if f == w!"mathbb" then letters r else (if Math.greekNames.contains f then [.cmd f] else []) ++ .mvar c :: letters r
    | .cmd f :: r => (if Math.greekNames.contains f then [.cmd f] else []) ++ letters r
    | .mvar c :: r => .mvar c :: letters r
    | _ :: r => letters r
  let rec formulasOf : Codes → Items → List (Codes × List PTok)
    | _, [] => []
    | w, i :: r => match i with
      | .mt ts => (w, inside ts) :: formulasOf [] r
      | i => formulasOf i.key r
  let fs := (formulasOf [] what).map fun (w, ts) => (w, ts, (ts.filter fun t => t.tok != .lbrace && t.tok != .rbrace).map (·.tok))
  let named := fs.filter fun (_, _, ks) => !(letters ks).isEmpty
  let ls := fs.flatMap fun (_, _, ks) => letters ks
  fs.all (fun (_, ts, _) => !(numberSymbolsIn (ts.length + 1) ts).contains key) && ls.all (fun l => ls.head? == some l) && match named with
    | [] => true
    | (w, _, ks) :: _ => ks.head? == some (.csym 123) || (ks.length == 1 && !w.isEmpty && !mentions.contains w)

/-- The words and signs that end the description of a set. -/
def endsSet (i : Item) : Bool := i.isIn [w!"and", w!"while", w!"where", w!"as", w!"then", [44], [59], [58]]

/-- What a sentence says that a symbol for a set of numbers is, where the symbol is the subject of `is the set of …` or stands alone before `=`, at the beginning of the sentence or of a part
of it: `$\mathbb{N}$ is the set of positive integers, and $\mathbb{N}_0=\mathbb{N}\cup\{0\}$.`, `Recall that $\mathbb{R}_+=(0,\infty)$.` `before`: the pieces before the formula `m`, the last one first;
`rest`: those behind it. A set that the reading does not know counts for a symbol that `varies` alone, and not behind words that begin a statement (`It follows that $\mathbb{N}=A\cup B$.`). -/
def saidOfNumbers (before rest : Items) (m : List PTok) : Option Items :=
  let equation := splitTop (fun t => t == .msym 61 || t == .cmd w!"coloneqq") (bodyOf m)
  match numberSymbol (match equation with | some (l, _, _) => l | none => bodyOf m) with
  | none => none
  | some (key, _) =>
    let bare : Bool := before.head?.all (·.isIn [w!"and", w!"while", [44], [59], [58]])
    let part : Bool := bare || before.head?.any (·.isIn [w!"that", w!"where", w!"if", w!"when", w!"since", w!"because", w!"as", w!"have", w!"moreover", w!"also", w!"furthermore", w!"set",
      w!"symbol", w!"now", w!"here"])
    match equation with
    | some (_, _, r) =>
      if part && rest.head?.all endsSet && ((numberSetValue r).isSome || (bare && varies key && isWrittenOut key [.mt r])) then some [.mt r] else none
    | none =>
      let what := rest.drop 1
      if starts ph!"is the set" rest && part && ((numberSetOf (what.takeWhile (!endsSet ·))).isSome || (bare && varies key)) then some what else none

/-! ### What a sentence says that a symbol is -/

/-- How a sentence gives a symbol a meaning: for the text after it (`given`, `Let $q$ be …`, `$q$ denotes …`), as something that holds already (`told`,
`Here $q$ is …`, `…, where $q$ denotes …`), as an object that there is (`bound`, `There is an element $e\in G$ with …`), or for every object of a
kind (`ranged`, `for every $e>0$`, `A permutation $\pi$ is even if …`). -/
inductive Naming where
  | given | told | bound | ranged
  deriving DecidableEq, Inhabited, Repr

/-- A formula whose symbols a sentence gives a meaning: the formula without its delimiters, how, whether the words are those of a name (`We write $q$ for …`:
a definition says this for the whole article), and what the sentence says of the symbols. -/
structure Telling where
  formula : List PTok
  how : Naming
  lasting : Bool
  what : Items
  deriving Inhabited

/-- Words with which a sentence recalls what it says of a symbol, or explains a formula. -/
def recalls : List Codes := [w!"recall", w!"recalls", w!"remember", w!"where", w!"here", w!"usual", w!"before", w!"above", w!"earlier", w!"again",
  w!"still", w!"previously", w!"already"]

/-- The words of the phrases that give a sentence its place in the text: `in the rest of this section`. -/
def placeWords : List Codes := [w!"throughout", w!"henceforth", w!"hereafter", w!"hereinafter", w!"in", w!"this", w!"the", w!"what", w!"follows",
  w!"following", w!"sequel", w!"from", w!"now", w!"on", w!"here", w!"for", w!"rest", w!"remainder", w!"of", w!"paper", w!"article", w!"note", w!"section",
  w!"subsection", w!"chapter", w!"work", w!"text", w!"appendix", w!"part", w!"proof", w!"thesis", w!"survey", w!"until", w!"end", w!"everywhere", w!"always",
  w!"unless", w!"otherwise", w!"stated", w!"noted", w!"mentioned", w!"specified", w!"as", w!"usual", w!"where", w!"and", w!"below", w!"whole", w!"entire",
  w!"present", w!"moreover", w!"also", w!"that", w!"we", w!"assume", w!"suppose", w!"understand", w!"it", w!"is", w!"understood"]

/-- `We write $\mathbb{N}=\{1,2,\dots\}$ for the set of positive integers.`, `Let $\mathbb{N}_0=\{0,1,2,\dots\}$ denote the set of nonnegative integers.`: the formula and the words name
the same set of numbers, and `Let $\mathbb{N}$ denote the set of positive integers.` says it. Behind a formula `the set of natural numbers` is the set that the formula writes out.
Without words so is `Let $\mathbb{N}=\{0,1,2,\dots\}$.`. -/
def namedNumbers (toks : List PTok) : List PTok :=
  if !toks.any (fun t => t.tok == .cmd w!"mathbb") then toks else
  let body := sentenceBody toks
  let is := items body
  let k := is.findIdx (·.isM)
  let before := is.take k
  let rest := is.drop (k + 1)
  let out : Option (List PTok) := do
    let .mt ts ← is[k]? | none
    let (l, _, r) ← splitTop (fun t => t == .msym 61 || t == .cmd w!"coloneqq") (bodyOf ts)
    let l := if l.getLast?.any (·.tok == .msym 58) then l.dropLast else l
    let _ ← numberSymbol l
    let v ← numberSetValue r
    let words ← match v with
      | .natural => some ph!"the set of nonnegative integers"
      | .positive => some ph!"the set of positive integers"
      | .positiveReals => some ph!"the set of positive real numbers"
      | .nonnegativeReals => some ph!"the set of nonnegative real numbers"
      | _ => none
    -- (what the words behind the formula say, `none` if they are no name)
    let (lead, what) ← match before.reverse, rest with
      | w :: u :: more, r =>
        if w.isIn [w!"write"] && u.isIn [w!"we", w!"us"] then
          let lead := if u.isIn [w!"us"] then (more.drop 1).reverse else more.reverse
          match r with
          | [] => some (lead, [])
          | f :: what => if f.isIn [w!"for"] then some (lead, what) else none
        else if w.isIn [w!"by"] && u.isIn [w!"denote"] && more.head?.any (·.isIn [w!"we"]) then (if r.isEmpty then none else some ((more.drop 1).reverse, r))
        else if w.isIn [w!"let"] then match r with
          | [] => some ((u :: more).reverse, [])
          | f :: what => if f.isIn [w!"be", w!"denote"] then some ((u :: more).reverse, what) else none
        else match r with
          | [] => some (before, [])
          | f :: what => if f.isIn [w!"denotes"] then some (before, what) else none
      | [w], r =>
        if w.isIn [w!"let", w!"write"] then match r with
          | [] => some ([], [])
          | f :: what => if (w.isIn [w!"let"] && f.isIn [w!"be", w!"denote"]) || (w.isIn [w!"write"] && f.isIn [w!"for"]) then some ([], what) else none
        else match r with
          | [] => some (before, [])
          | f :: what => if f.isIn [w!"denotes"] then some (before, what) else none
      | [], _ => none
    if !lead.all (·.isIn (placeWords ++ [[44], w!"we", w!"as", w!"usual", w!"and"])) || has [w!"suppose", w!"assume"] lead then none
    if what.isEmpty then (if v != .natural then none else some ()) else
      if numberSetOf what == some v || ([ph!"natural numbers", ph!"naturals"].contains (plainWords what) && (v == .natural || v == .positive)) then some () else none
    let p := posOf is
    let name : Item := fm p l
    -- (`Here $\mathbb{N}=\{0,1,2,\dots\}$.`)
    let lead := if has [w!"here", w!"usual"] lead then [] else lead
    -- (`Throughout, $\mathbb{N}$ denotes the set of nonnegative integers.`)
    let said := if lead.isEmpty then say p ph!"let" ++ [name] ++ say p (ph!"denote" ++ words) else [name] ++ say p (ph!"denotes" ++ words)
    some (flat (lead ++ said) ++ toks.drop body.length)
  out.getD toks

/-- Whether pieces are a phrase for the place of a sentence: `true` where the sentence says it for the text after it (`Throughout this paper,`), `false` where
it recalls it (`Here`, `As usual,`, `where`). -/
def placeOf (is : Items) : Option Bool :=
  let ws := is.filter fun i => i.key != [44]
  if ws.isEmpty || !ws.all (·.isIn placeWords) then none
  else if ws.any (·.isIn [w!"throughout", w!"henceforth", w!"hereafter", w!"hereinafter", w!"follows", w!"following", w!"sequel", w!"now", w!"rest", w!"remainder",
      w!"paper", w!"article", w!"note", w!"section", w!"subsection", w!"chapter", w!"work", w!"text", w!"appendix", w!"part", w!"proof", w!"thesis", w!"survey",
      w!"everywhere", w!"always", w!"below"]) then some true
  else if ws.any (·.isIn [w!"here", w!"usual", w!"where"]) then some false else none

/-- `Throughout, $\log$ is the natural logarithm and $\mathbb{N}$ is the set of positive integers.` as a sentence for each name, and `Throughout, $x$ denotes a real number and $n$
denotes a positive integer.` as `Throughout, $x$ denotes a real number and $n$ a positive integer.`: in the first one the words describe what the names mean, in the second one the names
are letters for any such objects. -/
def toldApart (toks : List PTok) : List (List PTok) :=
  let body := sentenceBody toks
  let is := items body
  let lead := is.takeWhile (!·.isM)
  let r := is.drop lead.length
  let verb (i : Item) : Bool := i.isIn [w!"is", w!"denotes"]
  let the (i : Item) : Bool := i.isIn [w!"the"]
  -- (how a part begins: `1` for `$x$ is a …`, `2` for `$x$ is the …`, `3` for `$x$ the …`)
  let begins (x : Items) : Nat := match x with
    | .mt _ :: v :: a :: w :: _ => if verb v && a.isIn [w!"a", w!"an"] && !w.isM then 1 else if verb v && the a && !w.isM then 2 else if the v && !a.isM then 3 else 0
    | _ => 0
  let joins (i : Item) : Bool := i.isIn [[44], w!"and"]
  let ks := (List.range r.length).filter fun (k : Nat) => k > 0 && begins (r.drop k) != 0 && (r[k - 1]?).any joins
  let kinds := begins r :: ks.map fun k => begins (r.drop k)
  if ks.isEmpty || placeOf lead != some true then [toks] else
  let parts : List Items := ((0 :: ks).zip (ks ++ [r.length])).map fun (a, b) => (r.take b).drop a
  if kinds.all (· == 1) then
    let v := (r.drop 1).take 1 |>.map fun i => match i with | .wd _ t => .wd w!"denotes" (W t.pos w!"denotes") | i => i
    [flat (lead ++ (parts.zipIdx.map fun (part, j) => part.take 1 ++ (if j == 0 then v else []) ++ part.drop 2).flatten) ++ toks.drop body.length]
  else if kinds.head? == some 2 && kinds.all (· != 1) then
    let bare (part : Items) : Items := (part.reverse.dropWhile joins).reverse
    parts.zipIdx.map fun (part, j) =>
      let part := bare part
      let p := posOf part
      let moved : Items := if j == 0 then lead else lead.map fun i => match i with | .wd w t => .wd w { t with pos := p } | .ot t => .ot { t with pos := p } | i => i
      let v : Items := if begins part == 3 then say p ph!"denotes" else []
      flat (moved ++ part.take 1 ++ v ++ part.drop 1) ++ (if j + 1 == parts.length then toks.drop body.length else [period p])
  else [toks]

/-- `We denote by $a\wedge b$ the minimum of $a$ and $b$.`, `Throughout, $a\wedge b=\min\{a,b\}$ and $a\vee b=\max\{a,b\}$.`, `For real numbers $a$ and $b$ we write $a\wedge b$ for
$\min\{a,b\}$.` as `We write $a\wedge b$ for $\min\{a,b\}$.`, a sentence for each of the two signs. Without this notation, the sign between two relations is read as `and`. -/
def minimaNamed (toks : List PTok) : List (List PTok) :=
  let signs : List (Tok × Tok) := [(.cmd w!"wedge", .cmd w!"min"), (.cmd w!"vee", .cmd w!"max")]
  if !toks.any (fun t => (signs.lookup t.tok).isSome) then [toks] else
  let body := sentenceBody toks
  let is := items body
  let bare (ts : List PTok) : List PTok := ts.filter fun t => ![Tok.lbrace, .rbrace, .cmd w!"left", .cmd w!"right"].contains t.tok
  let letter (t : PTok) : Bool := (letterAt [t]).isSome
  -- (`a\wedge b`)
  let named (ts : List PTok) : Option (Tok × PTok × PTok) := match bare ts with
    | [a, o, b] => (signs.lookup o.tok).bind fun m => if letter a && letter b && a.tok != b.tok then some (m, a, b) else none
    | _ => none
  -- (`\min\{a,b\}`)
  let value (ts : List PTok) : Option (Tok × List Tok) := match (bare ts).map fun (t : PTok) => t.tok with
    | [m, o, a, .msym 44, b, c] =>
      if ((o == .csym 123 && c == .csym 125) || (o == .msym 40 && c == .msym 41)) && signs.any (·.2 == m) then some (m, [a, b]) else none
    | _ => none
  let ofWord (i : Item) : Option Tok :=
    if i.isIn [w!"minimum", w!"min", w!"smaller", w!"lesser"] then some (.cmd w!"min") else if i.isIn [w!"maximum", w!"max", w!"larger", w!"greater"] then some (.cmd w!"max") else none
  -- (each sign with its letters and, in an equation, its value; the values, and the letters that the words name)
  let pieces : List (Option (List (Tok × PTok × PTok × Bool) × List (Tok × List Tok) × List Codes)) := is.map fun i => match i with
    | .mt ts =>
      let b := bodyOf ts
      match named b, value b, definingSides b with
      | some (m, x, y), _, _ => some ([(m, x, y, false)], [], [])
      | _, some v, _ => some ([], [v], [])
      | _, _, some (l, r) => (match named l, value r with
        | some (m, x, y), some (m', [u, v]) => if m == m' && ([u, v] == [x.tok, y.tok] || [u, v] == [y.tok, x.tok]) then some ([(m, x, y, true)], [], []) else none
        | _, _ => none)
      | _, _, none => match listedIn b, rangedLetters ts with
        | some ls, _ => some ([], [], ls)
        | none, some (ls, d) => if (bare d).map (·.tok) == [.cmd w!"mathbb", .mvar 82] then some ([], [], ls) else none
        | none, none => none
    | i => some ([], ((ofWord i).map fun m => (m, [])).toList, [])
  let found := pieces.filterMap id
  let all := found.flatMap (·.1)
  let open' := all.filter (!·.2.2.2)
  let values := found.flatMap (·.2.1)
  let said := found.flatMap (·.2.2)
  let own : List Codes := all.flatMap fun (_, x, y, _) => Natural.letters [x] ++ Natural.letters [y]
  let fits : Bool := open'.length == values.length && (open'.zip values).all fun ((m, x, y, _), (m', ls)) =>
    m == m' && (ls.isEmpty || ls == [x.tok, y.tok] || ls == [y.tok, x.tok])
  let frame : List Codes := (placeWords.filter fun w => ![w!"assume", w!"suppose", w!"unless", w!"otherwise", w!"that", w!"note"].contains w) ++ [[44], w!"let", w!"us", w!"denote",
    w!"denotes", w!"denoted", w!"by", w!"write", w!"stands", w!"stand", w!"be", w!"are", w!"use", w!"symbol", w!"symbols", w!"notation", w!"notations", w!"mean", w!"means", w!"a", w!"an",
    w!"set", w!"put", w!"define", w!"real", w!"number", w!"numbers", w!"two", w!"one", w!"ones", w!"any", w!"all", w!"every", w!"both", w!"their", w!"respectively", w!"to"]
  let tells : Bool := is.any (·.isIn [w!"write", w!"denote", w!"denotes", w!"denoted", w!"let", w!"set", w!"put", w!"define", w!"use", w!"stands", w!"stand", w!"mean", w!"means",
    w!"throughout", w!"henceforth", w!"hereafter", w!"hereinafter", w!"here", w!"usual", w!"always"])
  if pieces.any (·.isNone) || all.isEmpty || !fits || !tells || !said.all own.contains || !is.all fun i => i.isM || i.isIn frame || (ofWord i).isSome then [toks] else
  let p := posOf is
  let at' (t : Tok) : PTok := ⟨t, p, true⟩
  all.zipIdx.map fun ((m, x, y, _), j) =>
    let op : Tok := if m == .cmd w!"min" then .cmd w!"wedge" else .cmd w!"vee"
    flat (say p ph!"We write" ++ [fm p [x, at' op, y]] ++ say p ph!"for" ++ [fm p [at' m, at' (.csym 123), x, at' (.msym 44), y, at' (.csym 125)]]) ++
      (if j + 1 == all.length then toks.drop body.length else [period p])

/-- What stands before a list of formulas (the last piece first), from the place before one of them: `let` before the `C` of `let $A$, $B$ and $C$`. The number
is that of the formulas of the list before it. -/
def leadOf : Nat → Nat → Items → Nat × Items
  | 0, n, is => (n, is)
  | f + 1, n, is =>
    let skip (k : Nat) : Option Items :=
      if (is.take k).length == k && (is.take k).all (·.isIn [w!"and", [44]]) && (is[k]?).any (·.isM) then some (is.drop (k + 1)) else none
    match (skip 2).orElse fun _ => skip 1 with
    | some r => leadOf f (n + 1) r
    | none => (n, is)

/-- The names before a verb such as `denote`: a word of the sentence may stand between a formula and its verb (`$q$ always denotes …`). -/
def pastAdverb (is : Items) : Items := match is with
  | i :: r =>
    let adverbs : List Codes := [w!"always", w!"also", w!"now", w!"here", w!"usually", w!"often", w!"simply", w!"just", w!"again", w!"then", w!"will", w!"shall",
      w!"exclusively", w!"only", w!"solely", w!"throughout"]
    if !i.isIn adverbs then is else if r.head?.any (·.isIn adverbs) then r.drop 1 else r
  | [] => []

/-- Whether `set` is a verb after these pieces (the last one first): `we set`, and not `a finite set`. -/
def setsAfter (before : Items) : Bool := match before with
  | [] => true
  | i :: _ => i.isM || i.isIn [w!"we", w!"and", w!"now", w!"then", w!"also", w!"us", w!"may", w!"can", w!"first", w!"next", w!"finally", w!"again", w!"thus", w!"so", w!"here",
      w!"further", w!"moreover", w!"throughout", w!"to", [44], [59], [58]]

/-- The formulas that a sentence gives a meaning (`Telling`), with what it says of them, by the words around them. A symbol that a sentence only uses is none
of them (`Recall that $e<3$.`). -/
def tellings (ts : List PTok) : List Telling :=
  let is := items (sentenceBody ts)
  let dets : List Codes := [w!"a", w!"an", w!"the"]
  -- (`$\mathbb{N}$ is reserved for …`, `$\mathbb{N}$ is always used for …`)
  let serves : List (List Codes) := ([ph!"is", ph!"are", ph!"be", ph!"will be", ph!"shall be", ph!"is always", ph!"are always", ph!"always be", ph!"is only", ph!"is here"].flatMap fun v =>
    [ph!"reserved for", ph!"used for", ph!"used to denote", ph!"used as notation for", ph!"used as a notation for", ph!"used as shorthand for", ph!"understood as", ph!"understood to be",
      ph!"understood to mean", ph!"taken to be", ph!"taken to mean", ph!"meant to be", ph!"written for", ph!"our notation for", ph!"the notation for", ph!"a notation for", ph!"notation for",
      ph!"our symbol for", ph!"the symbol for", ph!"a symbol for"].map (v ++ ·)) ++
    [ph!"refers to", ph!"refer to", ph!"signifies", ph!"serves as notation for", ph!"serves as a notation for"]
  let article (r : Items) : Bool := r.head?.any (·.isIn (dets ++ [w!"some", w!"any", w!"one", w!"fixed"]))
  let equation (m : List PTok) : Option (List PTok) := (splitTop (fun t => t == .msym 61 || t == .cmd w!"coloneqq") (bodyOf m)).map fun (_, _, r) => r
  -- (how, a name, what is said, and whether that stands behind the formula)
  let find (k : Nat) (prev : Option (Naming × Bool)) (m : List PTok) : Option (Naming × Bool × Items × Bool) :=
    let before := (is.take k).reverse
    let rest := is.drop (k + 1)
    -- (`$q$-analog`, `$p$-group`)
    if rest.head?.any (·.key == [45]) || before.head?.any (·.key == [45]) then none else
    let how : Naming := if before.any (·.isIn recalls) then .told else .given
    let (_, lead) := leadOf 8 0 before
    let (_, tail) := leadOf 8 0 rest
    let value : Items := match equation m with | some r => [.mt r] | none => []
    -- `$q$ denotes …`, and `$p$ and $q$ denote …`
    let one := after [ph!"denotes", ph!"denote", ph!"stands for", ph!"stand for", ph!"designates", ph!"is defined as", ph!"is defined to be", ph!"is defined by",
      ph!"is short for", ph!"is shorthand for", ph!"is an abbreviation for"] (pastAdverb rest)
    let many := after [ph!"denote", ph!"stand for", ph!"designate", ph!"are defined as", ph!"are defined to be", ph!"are defined by", ph!"mean"] (pastAdverb tail)
    let means := (after [ph!"means", ph!"mean"] (pastAdverb rest)).filter fun r => article r || r.head?.any (·.isM)
    let means := if means.isSome || (bodyOf m).any (saysOf ·.tok) then means else (after serves (pastAdverb rest)).orElse fun _ => after serves (pastAdverb tail)
    -- `The function $\pi(x)$ counts the primes up to $x$.`
    let means := if means.isSome || !before.head?.any (·.isIn [w!"function", w!"symbol", w!"quantity"]) then means else (after [ph!"counts"] (pastAdverb rest)).map fun r => (ph!"number of".map fun w => Item.wd w ⟨.word w, 0, false⟩) ++ r
    -- `Here, $\mathbb{N}$ does not contain $0$.`
    let starts0 := if m.any (·.tok == .cmd w!"mathbb") then
        after [ph!"does not contain", ph!"does not include", ph!"do not contain", ph!"do not include", ph!"excludes", ph!"starts with", ph!"starts at", ph!"starts from",
          ph!"begins with", ph!"begins at", ph!"always starts with", ph!"always starts at", ph!"consists of", ph!"consist of", ph!"always consists of", ph!"comprises",
          ph!"has the smallest element", ph!"has the least element", ph!"has the first element", ph!"has smallest element", ph!"has least element"]
          ((after [ph!"of natural numbers", ph!"of all natural numbers", ph!"of integers", ph!"of real numbers", ph!"of numbers"] rest).getD rest)
      else none
    match one.orElse fun _ => many.orElse fun _ => means.orElse fun _ => starts0 with
    | some w => some (how, true, w, true)
    | none =>
    -- `Let $q$ …`, `Let the symbol $q$ …`
    let lead1 := if lead.head?.any (·.isIn [w!"symbol", w!"symbols", w!"letter", w!"letters", w!"notation", w!"notations", w!"expression", w!"abbreviation", w!"shorthand"]) then
      (if (lead.drop 1).head?.any (·.isIn dets) then lead.drop 2 else lead.drop 1) else lead
    let lead1 := if lead1.head?.any (·.isIn [w!"now", w!"further", w!"also", w!"again", w!"moreover", w!"furthermore", w!"then", w!"additionally", w!"finally", w!"instead"]) then
      lead1.drop 1 else lead1
    let verb (ws : List Codes) : Bool := lead1.head?.any (·.isIn ws)
    if verb [w!"let"] then
      let w := (after [ph!"be defined as", ph!"be defined by", ph!"be given by", ph!"be", ph!"always denote", ph!"denote", ph!"stand for", ph!"designate", ph!"mean"] tail).getD tail
      -- (`Let $q$ be as above.`)
      if w.head?.any (·.isIn [w!"as"]) then none else some (how, false, value ++ w, value.isEmpty)
    else
    let ofPlace : Bool := tail.head?.any (·.isIn [w!"on", w!"at", w!"for", w!"as", w!"in", w!"over", w!"under", w!"when", w!"where", w!"modulo", w!"near", w!"with"])
    -- (`the set $S$`)
    let isVerb : Bool := setsAfter (lead1.drop 1)
    -- `We work with $\mathbb{N}=\{1,2,\dots\}$.`
    if verb [w!"with"] && (lead1.drop 1).head?.any (·.isIn [w!"work", w!"works", w!"working", w!"start"]) && !value.isEmpty && m.any (·.tok == .cmd w!"mathbb") then
      some (how, true, value, false)
    else if verb [w!"fix", w!"choose", w!"pick", w!"select", w!"put", w!"define", w!"introduce"] || (verb [w!"set"] && isVerb) then
      some (how, verb [w!"set", w!"put", w!"define", w!"introduce"], value ++ tail, value.isEmpty)
    else if verb [w!"consider", w!"take"] then
      -- (`Consider $f$ on $[0,1]$.`: no new object)
      if ofPlace && (bodyOf m).all fun t => !saysOf t.tok then none else some (how, false, value ++ tail, value.isEmpty)
    else
    -- (`From now on, we write $a_n$ for $n^2$.`: what the notation stands for, and no range)
    let writes : Bool := verb [w!"write", w!"writes", w!"writing"] && value.isEmpty && match tail with
      | [_, .mt r] => !(bodyOf r).any fun t => saysOf t.tok
      | _ => false
    let ranged : Bool := (after [ph!"for some", ph!"for every", ph!"for all", ph!"for each", ph!"for any"] tail).isSome ||
      (!writes && starts ph!"for" tail && (tail.drop 1).head?.any (·.isM))
    let naming := if ranged then none else after [ph!"for", ph!"to denote", ph!"to mean", ph!"to stand for", ph!"to refer to", ph!"instead of", ph!"in place of",
      ph!"as shorthand for", ph!"as a shorthand for", ph!"as an abbreviation for", ph!"as short for", ph!"as notation for", ph!"as a notation for", ph!"as the symbol for", ph!"as a symbol for"] (pastAdverb tail)
    let another : Bool := tail.head?.any (·.isIn [w!"with", w!"where", w!"such", w!"if", w!"when", w!"whenever", w!"as"]) || starts ph!"for some" tail
    if verb [w!"write", w!"writes", w!"writing"] then
      match naming with
      | some w => some (how, true, w, true)
      | none => if value.isEmpty || another then none else some (how, true, value, false)
    else if verb [w!"use", w!"using", w!"reserve", w!"employ", w!"adopt"] && (naming.isSome || (!value.isEmpty && lead1.length < lead.length)) then
      some (how, true, naming.getD value, naming.isSome)
    else if lead.head?.any (·.isIn [w!"notation", w!"convention", w!"abbreviation"]) && !value.isEmpty then some (how, true, value, false)
    -- `By $q$ we mean …`, `denote … by $q$`
    else if lead.head?.any (·.isIn [w!"by"]) then
      let back := lead.drop 1
      -- (`We denote by $\mathbb{Z}$ the set of integers and by $\mathbb{Q}$ the set of rational numbers.`, `We denote the integers by $\mathbb{Z}$ and the rational numbers by
      -- $\mathbb{Q}$.`: each name with its own words)
      let goesOn : Bool := tail.head?.any (·.isIn [w!"and", [44], [59]])
      let own (w : Items) : Items := ((cut [ph!", and by", ph!"and by", ph!", by", ph!"; by"] w).map (·.1)).getD w
      let second : Bool := back.head?.any (·.isIn [w!"and", [44], [59]]) && tail.head?.any (·.isIn dets) && back.any (·.isIn [w!"denote", w!"denotes", w!"denoting"])
      if second then some (how, true, own tail, true) else
      match after [ph!"we mean", ph!"we denote", ph!"we understand", ph!"we shall mean", ph!"we will mean", ph!"we always mean", ph!"we refer to", ph!"we designate", ph!"one means",
          ph!"is meant", ph!"will be meant"] tail with
      | some w => some (how, true, w, true)
      | none =>
        let j := back.findIdx (·.isIn [w!"denote", w!"denotes", w!"denoted", w!"denoting", w!"abbreviate", w!"abbreviated"])
        if j == back.length then none else
        let said := ((back.take j).reverse).filter fun i => !i.isIn [w!"usually", w!"often", w!"simply", w!"always", w!"also", w!"as", w!"usual"]
        let said := match cutLast [ph!"by" ++ [[0]] ++ ph!", and", ph!"by" ++ [[0]] ++ ph!"and", ph!"by" ++ [[0]] ++ ph!","] said with
          | some (_, _, r) => r
          | none => said
        if !said.isEmpty then some (how, true, said, false)
        else if !tail.isEmpty && !goesOn then some (how, true, own tail, true)
        else some (how, true, ((((back.drop (j + 1)).dropWhile (·.isIn [w!"is", w!"are", w!"be", w!"will", w!"shall", w!"can", w!"may", w!"usually", w!"often", w!"always"])).takeWhile
          (·.key != [44])).reverse), false)
    -- `…, denoted $q$, …`, `we call this number $q$`
    else if lead.head?.any (·.isIn [w!"denoted"]) || (lead.head?.any (·.isIn [w!"written"]) && (lead.drop 1).head?.any (·.isIn [w!"is", w!"are", w!"be"]) && value.isEmpty && tail.isEmpty) then some (how, true, ((lead.drop 1).takeWhile (·.key != [44])).reverse, false)
    -- (not `is called the geometric mean of $a$ and $b$`)
    else if (lead.take 5).any (·.isIn [w!"call", w!"called"]) && (lead.take 5).all (fun i => !i.isM) && tail.isEmpty &&
        !lead.head?.any (·.isIn [w!"of", w!"in", w!"for", w!"to", w!"by", w!"at", w!"on", w!"with", w!"from", w!"between", w!"over", w!"than"]) then
      some (how, true, ((lead.takeWhile (!·.isIn [w!"call", w!"called"])).reverse), false)
    else
    let isA := after [ph!"is always", ph!"are always", ph!"will always be", ph!"will be", ph!"shall be", ph!"is", ph!"are"] tail
    -- `Throughout, $q$ is a …`, `Here $q=5$.`, `…, where $q$ is …`
    let place := (if lead.all (!·.isM) then placeOf lead.reverse else none).orElse fun _ => if lead.head?.any (·.isIn [w!"where"]) then some false else none
    let placed : Option Naming := match place with
      | some b => some (if b && !before.any (·.isIn [w!"recall", w!"where", w!"usual", w!"before"]) then .given else .told)
      | none => none
    match placed, isA with
    | some h, some r => if article r then some (h, h == .given, r, true) else none
    | some h, none => if value.isEmpty then none else some (h, h == .given, value, false)
    | none, _ =>
    -- (`Suppose that $\pi$ is a wibble.`)
    let assumed : Bool := (lead.take 2).any (·.isIn [w!"suppose", w!"assume", w!"supposing", w!"assuming"])
    if assumed && isA.any article then some (.told, false, isA.getD [], true) else
    -- `Let $p$ denote …, and $q$ the …`
    let joined := before.head?.any (·.isIn [w!"and", [44], [59], w!"while"])
    let next := match after [ph!"for", ph!"is", ph!"are", ph!"be", ph!"to be"] rest with | some r => r | none => rest
    match prev, joined && next.head?.any (·.isIn (dets ++ [w!"its", w!"their"])) with
    | some (h, l), true => some (h, l, next, true)
    | _, _ =>
    match saidOfNumbers before rest m with
    | some w => some (.told, false, w, equation m |>.isNone)
    | none =>
    -- `$\mathbb{N}$ is the set of …`, `$e$ is the identity of …`
    let alone := after [ph!"is the", ph!"is an", ph!"is a"] rest
    if before.isEmpty && alone.any (fun r => (r.take 3).any (·.isIn [w!"set", w!"field", w!"identity", w!"neutral", w!"unit", w!"unity", w!"trivial", w!"idempotent"])) then
      some (.told, false, rest.drop 1, true) else
    -- `Its charge is $q$.`, `The charge of $C$ is $q(C)=1$.`
    if rest.isEmpty && lead.head?.any (·.isIn [w!"is", w!"are"]) then
      let np := (((lead.drop 1).takeWhile (·.key != [44])).reverse)
      if np.any (·.isIn [w!"limit", w!"value", w!"values", w!"sum", w!"integral", w!"area", w!"volume", w!"length", w!"circumference", w!"probability", w!"constant", w!"number",
          w!"base", w!"maximum", w!"minimum", w!"ratio", w!"supremum", w!"infimum", w!"measure", w!"angle", w!"perimeter", w!"expectation", w!"mean", w!"then", w!"answer",
          w!"solution", w!"root", w!"zero", w!"result", w!"product", w!"quotient", w!"derivative", w!"norm", w!"radius", w!"distance", w!"if", w!"that", w!"there"]) ||
        !np.head?.any (·.isIn [w!"its", w!"the", w!"their", w!"his", w!"this"]) then none else some (.told, false, np, false)
    else
    -- `Fix a wibble $q$.`, `there is an element $e$ with …`, `for every prime $p$`
    -- (`write $q$ for $\pi$`, `$q$ stands for $\pi$`: what `$q$` means, and nothing about `$\pi$`)
    let rec valued : Nat → Items → Bool
      | 0, _ => false
      | f + 1, lead =>
        let words := lead.takeWhile (!·.isM)
        let r := lead.drop words.length
        let l := ((leadOf 8 0 (r.drop 1)).2).dropWhile (·.isIn [w!"the", w!"letter", w!"letters", w!"symbol", w!"symbols", w!"notation"])
        words.head?.any (·.isIn [w!"for"]) &&
          ((words.drop 1).head?.any (·.isIn [w!"stand", w!"stands", w!"short", w!"shorthand", w!"abbreviation", w!"notation", w!"symbol"]) ||
            (words.length == 1 && (l.head?.any (·.isIn [w!"write", w!"writes", w!"writing", w!"use", w!"using", w!"reserve", w!"employ", w!"adopt"]) || valued f l)))
    if valued 8 lead then none else
    -- (`Let $H$ be a wibble with an edge $e\in H$.`, `… with projection $\pi\colon S\to T$.`: the objects that belong to the one which the sentence introduces)
    let begins (i : Item) : Bool := i.isIn [w!"let", w!"suppose", w!"assume", w!"fix", w!"consider", w!"take", w!"choose", w!"pick", w!"given"]
    let having (i : Item) : Bool := i.isIn [w!"with", w!"having", w!"containing", w!"whose"]
    let rec opened : Items → Bool
      | [] => false
      | i :: r => begins i || (!i.isIn [w!"every", w!"each", w!"any", w!"all", w!"no", w!"if", w!"for", w!"whenever", w!"when", w!"where", w!"there"] && opened r)
    let says (ok : Tok → Bool) : Bool := match splitTop saysOf (bodyOf m) with
      | some (l, r, _) => ok r.tok && (match Natural.letterAt l with
        | some (_, more) => more.head?.all fun t => t.tok == .msym 95 || t.tok == .msym 40 || t.tok == .msym 44
        | none => false)
      | none => false
    let member : Bool := says fun t => t == .cmd w!"in" || t == .cmd w!"colon" || t == .msym 58
    if lead.head?.any (·.isIn [w!"with", w!"and", [44]]) && member && opened lead then some (how, false, tail, false) else
    -- (`a subgroup of $\Gamma$`: a use)
    if lead.head?.any (·.isIn mentions) then none else
    let rec nounWords : Items → Items
      | [] => []
      | i :: r => match i with
        | .wd w _ => if w == w!"set" && !setsAfter r then i :: nounWords r
          else if (mentions.contains w && w != w!"of") || introducers.contains w || dets.contains w || w == w!"no" then [] else i :: nounWords r
        | _ => []
    let words := nounWords lead
    let det := lead.drop words.length
    let own := words.takeWhile (!·.isIn [w!"and", [44]])
    let link := lead.drop own.length
    let link := if link.head?.any (·.isIn dets) then link.drop 1 else link
    if !own.isEmpty && own.length ≤ 6 && says (fun _ => true) && opened link &&
        (link.head?.any having || (link.head?.any (·.isIn [w!"and", [44]]) && (link.takeWhile (!begins ·)).any having)) then
      some (how, false, own.reverse ++ tail, false) else
    -- (`a wibble of exponent $q$`, `an element of order $n$`: the number belongs to what the text has said before)
    let isPlural (i : Item) : Bool := i.key.getLast? == some 115
    let parameter : Bool := (words.drop 1).any (·.isIn [w!"of"]) && !words.head?.any isPlural
    -- (the words that begin a range, a condition or a number of objects: what stands before them does not say that there is this object)
    let begins' : List Codes := [[44], w!"such", w!"that", w!"for", w!"if", w!"every", w!"each", w!"any", w!"all", w!"no", w!"whenever", w!"when", w!"where", w!"which", w!"whose",
      w!"many", w!"few", w!"at", w!"most", w!"least", w!"more", w!"fewer", w!"than", w!"exactly", w!"precisely", w!"only"]
    -- (`There are nice exponents $p$ and $q$ with $q>7$.`)
    let among := lead.takeWhile fun (i : Item) => !i.isM && !i.isIn begins'
    let thereAre : Bool := lead.head?.any (fun i => isPlural i && !i.isIn [w!"thus", w!"always", w!"plus", w!"minus", w!"times", w!"perhaps"]) &&
      (among.zip (among.drop 1)).any fun ((a, b) : Item × Item) => a.isIn [w!"are"] && b.isIn [w!"there"]
    let from? : Option Naming := if parameter then none else if thereAre then some .bound else match det with
      | [] => none
      | d :: more =>
        let chosen (i : Item) : Bool := i.isIn [w!"let", w!"fix", w!"choose", w!"pick", w!"take", w!"consider", w!"introduce", w!"select", w!"given"]
        -- (`There is a nice wibble $H$ with a nice edge $e$.`)
        let exists_ : Bool := (more.take 6).any (·.isIn [w!"there", w!"exists", w!"exist", w!"has", w!"have", w!"contains", w!"contain", w!"admits", w!"find", w!"obtain",
          w!"get"]) || (more.takeWhile fun (i : Item) => !i.isIn begins').any (·.isIn [w!"there", w!"exists", w!"exist"])
        if words.length > 6 then none
        else if d.isIn [w!"a", w!"an"] then (if words.isEmpty then none else some (if more.head?.any chosen then how else if exists_ then .bound else .ranged))
        -- (`Consider the projection $\pi$ of $E$.`: it may be one that the text has introduced)
        else if d.isIn [w!"the"] then (if !words.isEmpty && more.head?.any (·.isIn [w!"fix", w!"consider", w!"introduce"]) then some .told else none)
        else if chosen d then (if words.isEmpty then none else some how)
        -- (`There exist $n$ nice wibbles.`: the letter is their number)
        else if words.isEmpty && d.isIn [w!"exist"] && (match rest.head? with
          | some (.wd w _) => ![w!"such", w!"with", w!"in", w!"on", w!"of", w!"from", w!"for", w!"satisfying", w!"having", w!"so", w!"and", w!"or", w!"which", w!"that", w!"where",
              w!"whose", w!"as", w!"at", w!"both", w!"between", w!"to", w!"if", w!"when", w!"then"].contains w
          | _ => false) then none
        else if d.isIn [w!"some", w!"exists", w!"exist"] then some .bound
        else if d.isIn [w!"every", w!"all", w!"each", w!"any", w!"for", w!"distinct", w!"two", w!"no"] then some .ranged else none
    from?.map fun h => (h, false, words.reverse ++ tail, false)
  let rec go : Nat → Nat → Option (Naming × Bool) → List (Nat × Telling × Bool)
    | 0, _, _ => []
    | f + 1, k, prev => match is[k]? with
      | none => []
      | some (.mt m) => (match find k prev m with
        | some (how, lasting, what, behind) => (k, { formula := bodyOf m, how, lasting, what }, behind) :: go f (k + 1) (some (how, lasting))
        | none => go f (k + 1) prev)
      | some _ => go f (k + 1) prev
  let found := go (is.length + 1) 0 none
  -- (what is said of a symbol ends where the sentence turns to the next one, and each of a list has its own part, `the sets of integers and of reals`)
  found.map fun (k, t, behind) =>
    let n0 := (leadOf 8 0 (is.take k).reverse).1
    let n1 := (leadOf 8 0 (is.drop (k + 1))).1
    let what := if !behind then t.what else
      let start := is.length - t.what.length
      match found.find? fun (k', _, _) => k' ≥ start with
      | some (k', _, _) => ((t.what.take (k' - start)).reverse.dropWhile (·.isIn [w!"and", w!"while", w!"by", w!"let", w!"write", w!"we", w!"where", [44], [59]])).reverse
      | none => t.what
    if n0 + n1 == 0 then { t with what } else
    let own := what.filter fun i => !i.isIn [w!"respectively", w!"resp"]
    let parts := own.foldr (fun (i : Item) (acc : List Items) => if i.isIn [[44], w!"and"] then [] :: acc else match acc with | p :: r => (i :: p) :: r | [] => [[i]]) [[]]
    let parts := parts.filter (!·.isEmpty)
    match (if parts.length == n0 + n1 + 1 then parts[n0]? else none) with
    | some p => { t with what := p }
    | none => { t with what := own }

/-- `Zero is not a natural number.`, `In this paper $0$ is not an element of $\mathbb{N}$.`, `We do not regard $0$ as a natural number.`, `We exclude $0$ from
$\mathbb{N}$.`, `We follow the convention that $0\notin\mathbb{N}$.`: that `\mathbb{N}` does not have its usual meaning. -/
def withoutZero (ts : List PTok) : List Telling :=
  let is := items (sentenceBody ts)
  let zero (i : Item) : Bool := i.isIn [w!"zero"] || (match i with | .mt m => (bodyOf m).map (·.tok) == [.mnum 0] | _ => false)
  let nat (i : Item) : Bool := match i with | .mt m => (bodyOf m).head?.any (·.tok == .cmd w!"mathbb") && (bodyOf m).any (·.tok == .mvar 78) | _ => false
  let k := is.findIdx zero
  let behind := is.drop (k + 1)
  let verb (ws : List Codes) : Bool := k > 0 && (is[k - 1]?).any (·.isIn ws)
  let denied : Option Items := if verb [w!"exclude", w!"excluding", w!"omit", w!"remove"] then after [ph!"from"] behind
    else if verb [w!"regard", w!"consider", w!"count", w!"view", w!"treat", w!"include", w!"see"] && k > 1 && (is[k - 2]?).any (·.isIn [w!"not", w!"never"]) then some behind
    else after [ph!"is not", ph!"is never", ph!"is no", ph!"does not belong to", ph!"does not lie in", ph!"does not count as", ph!"is excluded from"] behind
  let ofNaturals (w : Items) : Bool :=
    let w := (w.take 7).takeWhile (·.key != [44])
    ((w.zip (w.drop 1)).any fun (a, b) => a.isIn [w!"natural"] && b.isIn [w!"number", w!"numbers"]) || w.any nat
  let notIn (i : Item) : Bool := match i with
    | .mt m =>
      let ks := ((bodyOf m).map (·.tok)).filter fun t => t != .lbrace && t != .rbrace
      ks == [.mnum 0, .cmd w!"notin", .cmd w!"mathbb", .mvar 78] || ks == [.mnum 0, .cmd w!"not", .cmd w!"in", .cmd w!"mathbb", .mvar 78]
    | _ => false
  if denied.any ofNaturals || is.any notIn then
    [{ formula := [⟨.cmd w!"mathbb", 0, true⟩, ⟨.lbrace, 0, true⟩, ⟨.mvar 78, 0, true⟩, ⟨.rbrace, 0, true⟩], how := .given, lasting := true, what := [] }] else []

/-- What the formulas of a sentence say of symbols for sets of numbers, where it is another set than the one that the symbol stands for: `Let $x\in\mathbb{R}_+=(0,\infty)$.`, `a function on
$\mathbb{N}=\{1,2,\dots\}$`. -/
def setsInPassing (ts : List PTok) : List Telling :=
  let rec go : Nat → List PTok → List Telling
    | 0, _ => []
    | f + 1, m => match splitTop saysOf m with
      | none => []
      | some (l, e, r) =>
        let right := match splitTop saysOf r with | some (r, _, _) => r | none => r
        (match (if e.tok == .msym 61 then numberSymbol l else none), numberSetValue right with
          | some (_, usual), some k => if usual == k then [] else [{ formula := l ++ e :: right, how := .told, lasting := false, what := [.mt right] }]
          | _, _ => []) ++ go f r
  if !ts.any (·.tok == .cmd w!"mathbb") || !ts.any (·.tok == .msym 61) then [] else
  (formulas ts).flatMap fun (_, m) => (partsTop (·.tok == .msym 44) 0 [] m).flatMap (go 8)

/-- The symbols for sets of numbers of which a sentence says that they are another set than the one that they stand for (`$\mathbb{N}$ is the set of positive integers`), or, for a symbol that
`varies`, a set that the reading does not compare with it (`isWrittenOut`): each with what it stands for. -/
def otherSets (ts : List PTok) : List (Codes × NumberSet) :=
  if !ts.any (·.tok == .cmd w!"mathbb") || !ts.any (fun t => t.tok == .msym 61 || t.tok == .cmd w!"coloneqq" || t.tok == .word w!"set") then [] else
  let is := items (sentenceBody ts)
  -- (`tellings` ends the description at the next letter, `the set of all integers $n$ with $n\ge1$`)
  let described (t : Telling) : Items :=
    let rest := is.drop (is.findIdx (fun i => match i with | .mt m => bodyOf m == t.formula | _ => false) + 1)
    (if starts ph!"is the set" rest then rest.drop 1 else t.what).takeWhile (!endsSet ·)
  (setsInPassing ts ++ tellings ts).filterMap fun t =>
    match numberSymbol (match splitTop saysOf t.formula with | some (l, _, _) => l | none => t.formula) with
    | none => none
    | some (key, usual) =>
      let what := described t
      let isSet : Bool := match what with
        | .mt _ :: _ => true
        | a :: b :: _ => a.isIn [w!"the"] && b.isIn [w!"set"]
        | _ => false
      let value := numberSetOf what
      if isSet && value != some usual && (value.isSome || (varies key && isWrittenOut key what)) then some (key, usual) else none

/-- The words for a set of numbers in a message. -/
def NumberSet.words : NumberSet → Codes
  | .natural => w!"the integers $n\\ge0$"
  | .positive => w!"the integers $n\\ge1$"
  | .integers => w!"the integers"
  | .rationals => w!"the rational numbers"
  | .reals => w!"the real numbers"
  | .positiveReals => w!"$(0,\\infty)$"
  | .nonnegativeReals => w!"$[0,\\infty)$"
  | .complex => w!"the complex numbers"

/-- The names at the head of the parts of a list, each with its subscript: a numeral (`some`), or another one (`some []`, `a_n`), and whether arguments follow
it (`V(P)`). No name is a letter with an exponent (`x^{(n)}`) or a term (`n+1`). -/
def namesOfList (ts : List PTok) : List (Codes × Option Codes × Bool) :=
  (partsTop (·.tok == .msym 44) 0 [] ts).flatMap fun p =>
    let isOpen (r : List PTok) : Bool := r.head?.any (·.tok == .msym 40)
    let fused : List (Codes × Option Codes × Bool) := match p with
      | t :: r => (match t.tok with
        | .cmd n => if isFused t || Math.isOwnName n then [(Math.cmdKey n, if n.take 2 == [64, 59] && r.head?.any (·.tok == .msym 95) then some [] else none, isOpen r)] else []
        | _ => [])
      | [] => []
    if !fused.isEmpty then fused else
    -- (a letter with an index, arguments or nothing behind it, not `n!` or `n+1`)
    let alone : Bool := match atom p with
      | some (_, _, r) => (match r with
        | u :: r' => u.tok == .msym 40 || saysOf u.tok || (u.tok == .msym 95 && (script r').2.head?.all fun v => v.tok == .msym 40 || saysOf v.tok)
        | [] => true)
      | none => true
    let applied : Bool := match atom p with | some (_, _, r) => isOpen (if r.head?.any (·.tok == .msym 95) then (script (r.drop 1)).2 else r) | none => false
    if alone then ((symbolsOf p).take 1).map fun x => (x.1, x.2, applied) else []

/-- The names of a telling, each with its subscript (`namesOfList`): the letters of a list or of a tuple, the `f` of `f(x)`, the components of
`G=(V,E)`, the `a` of `(a_n)_{n\ge1}` and the `e` of `0\le e\le\frac12`. -/
def Telling.names (t : Telling) : List (Codes × Option Codes × Bool) :=
  -- (the inside of the brackets at the head of a tuple or a sequence)
  let strip (ts : List PTok) : List PTok :=
    let ts := ts.dropWhile (·.tok == .cmd w!"left")
    match ts with
    | o :: r =>
      if o.tok != .msym 40 && o.tok != .csym 123 then ts else
      let rec close : Nat → List PTok → List PTok
        | _, [] => []
        | d, u :: us => let s := bracketStep u.tok; if s.2 == 1 && d == 0 then [] else u :: close (d + s.1 - s.2) us
      close 0 r
    | [] => []
  let isOrder (e : PTok) : Bool := isBound e.tok
  match splitTop saysOf t.formula with
  -- (`We write $(x,y)$ for the inner product of $x$ and $y$.`)
  -- (but `Define $(a_n)$ by …`: a sequence)
  | none =>
    let inner := namesOfList (strip t.formula)
    if t.lasting && !(inner.length == 1 && inner.all fun x => x.2.1.isSome) then namesOfList t.formula else inner
  | some (l, e, r) =>
    let own := namesOfList (strip l)
    if own.isEmpty && isOrder e then namesOfList (match splitTop saysOf r with | some (m, _, _) => strip m | none => strip r) else
    own ++ (if (e.tok == .msym 61 || isDefSign e) && ((r.dropWhile (·.tok == .cmd w!"left")).head?.any (·.tok == .msym 40)) then namesOfList (strip r) else [])

/-! ### What a symbol means already -/

/-- `Here, $\mathbb{N}$ does not contain $0$.`, `We use the convention that $0\notin\mathbb{N}$.`, `Throughout, $\mathbb{N}$ starts with $1$.`, `We stress that $0$ is not an element of
$\mathbb{N}$.`: a sentence that only says whether `0` is a natural number. -/
def withZero (is : Items) : Option (List (List PTok × Codes × NumberSet)) :=
  let lead := is.takeWhile (!·.isM)
  let front : List Codes := placeWords ++ [[44], w!"note", w!"set", w!"use", w!"adopt", w!"convention", w!"particular", w!"with", w!"our", w!"notation", w!"recall", w!"remember",
    w!"stress", w!"emphasize", w!"emphasise", w!"us", w!"natural", w!"numbers"]
  let number (i : Item) : Option Nat := match i with
    | .mt ts => (match inside ts with | [t] => (match t.tok with | .mnum n => some n | _ => none) | _ => none)
    | i => if i.isIn [w!"zero", w!"0"] then some 0 else if i.isIn [w!"one", w!"1"] then some 1 else none
  let natural : List Tok := [.cmd w!"mathbb", .lbrace, .mvar 78, .rbrace]
  let isN (ts : List Tok) : Bool := (ts.filter fun t => t != .lbrace && t != .rbrace) == [.cmd w!"mathbb", .mvar 78]
  let set : NumberSet → Option (List (List PTok × Codes × NumberSet)) := fun k => some [(natural.map (⟨·, 0, true⟩), w!"\\mathbb{N}", k)]
  if !lead.all (front.contains ·.key) then none else
  match is.drop lead.length with
  | .mt m :: r =>
    let ks : List Tok := (inside m).map (·.tok)
    if r.isEmpty then
      (match ks with
      | .mnum 0 :: .cmd c :: s => if c == w!"notin" && isN s then set .positive else if c == w!"in" && isN s then set .natural else
          (match c == w!"not", s with | true, .cmd d :: s' => if d == w!"in" && isN s' then set .positive else none | _, _ => none)
      | _ => none)
    else if ks == [.mnum 0] then
      let ofN (r : Option Items) : Bool := match r with | some [.mt g] => isN ((inside g).map (·.tok)) | _ => false
      if ofN (after [ph!"is not an element of", ph!"is no element of", ph!"does not belong to", ph!"is not in", ph!"is not contained in"] r) then set .positive
      else if ofN (after [ph!"is an element of", ph!"belongs to", ph!"is in", ph!"is contained in"] r) then set .natural else none
    else if !isN ks then none else
      let r := (after [ph!"of natural numbers", ph!"of all natural numbers"] r).getD r
      (match after [ph!"does not contain", ph!"does not include", ph!"excludes"] r with
      | some [i] => if number i == some 0 then set .positive else none
      | _ =>
        (match after [ph!"starts with", ph!"starts at", ph!"starts from", ph!"begins with", ph!"begins at", ph!"start with", ph!"start at", ph!"start from", ph!"begin with",
            ph!"begin at"] r with
        | some [i] => if number i == some 1 then set .positive else if number i == some 0 then set .natural else none
        | _ =>
          (match after [ph!"contains", ph!"includes"] r with
          | some [i] => if number i == some 0 then set .natural else none
          | _ => none)))
  | _ => none

/-- The symbols for sets of numbers that a sentence explains, each with the tokens of the symbol and the set, if the sentence says nothing else: `Throughout,
$\mathbb{N}$ denotes the set of positive integers.` -/
def numberConvention (ts : List PTok) : Option (List (List PTok × Codes × NumberSet)) :=
  let is := items (sentenceBody ts)
  if let some r := withZero is then some r else
  let tells := tellings ts
  let words : List Codes := placeWords ++ [w!"let", w!"write", w!"use", w!"set", w!"put", w!"define", w!"denote", w!"denoted", w!"by", w!"mean", w!"symbol", w!"symbols", w!"letter",
    w!"notation", w!"standard", w!"will", w!"shall", w!"to", w!"are", w!"recall", w!"remember", [44]]
  -- (words that say something else: `We write $\mathbb{N}=\{1,2,\dots\}$ in Section 2 only.`, `… and not the set of nonnegative integers.`)
  let links : List Codes := words ++ [w!"be", w!"denotes", w!"denoting", w!"stand", w!"stands", w!"standing", w!"designate", w!"designates", w!"means", w!"meant", w!"meaning", w!"defined",
    w!"written", w!"short", w!"shorthand", w!"abbreviation", w!"abbreviate", w!"abbreviated", w!"reserve", w!"reserved", w!"used", w!"using", w!"writing", w!"writes", w!"taken", w!"refer",
    w!"refers", w!"signifies", w!"serves", w!"employ", w!"adopt", w!"convention", w!"work", w!"with", w!"while", w!"then", w!"again", w!"further", w!"furthermore", w!"additionally", w!"finally",
    w!"instead", w!"place", w!"our", w!"a", w!"an", w!"one", w!"have", w!"respectively", w!"namely", [59], [58], [40], [41]]
  let told : List Codes := tells.flatMap fun t => t.what.map (·.key)
  let more : Bool := is.any fun i => !i.isM && !links.contains i.key && !told.contains i.key
  let pre := is.takeWhile (!·.isM)
  let first : List Codes := match tells with | t :: _ => t.what.map (·.key) | [] => []
  let said : Nat := (tells.map fun t => ((t.what.filter (·.isM)).length : Nat)).foldl (· + ·) 0
  let values : Nat := (tells.filter fun t => (splitTop (fun t => t == .msym 61 || t == .cmd w!"coloneqq") t.formula).isSome).length
  if tells.isEmpty || more || tells.any (·.how == .bound) || !pre.all (fun i => words.contains i.key || first.contains i.key) ||
      (is.filter (·.isM)).length + values != tells.length + said then none else
  tells.mapM fun t => do
    let (sym, v) := match splitTop (fun t => t == .msym 61 || t == .cmd w!"coloneqq") t.formula with
      | some (l, _, r) => (l, some r)
      | none => (t.formula, none)
    let (key, _) ← numberSymbol sym
    let kind ← match v with
      -- (`$\mathbb{N}=\{1,2,\dots\}$ denotes the positive integers`: both say the same)
      | some r => do
        let k ← numberSetValue r
        let more := t.what.filter fun i => match i with | .mt ts => bodyOf ts != r && ts != r | _ => true
        if more.isEmpty || numberSetOf more == some k then some k else none
      | none => numberSetOf t.what
    some (sym, key, kind)

/-- A sentence that only says for which sets of numbers its symbols stand, where it gives them another meaning than they have: in the words that are read as a
definition. The symbols with the meaning that they have already are left out. -/
def numberSets (ts : List PTok) : Option (List PTok) := do
  let all ← numberConvention ts
  let own := all.filter fun (sym, _, k) => (numberSymbol sym).map (·.2) != some k
  let p := (ts.head?.map (·.pos)).getD 0
  let math (xs : List Tok) : List PTok := (⟨.mopen, p, true⟩ :: xs.map fun t => ⟨t, p, true⟩) ++ [⟨.mclose, p, true⟩]
  let word (w : Codes) : PTok := W p w
  let intZ : List Tok := [.cmd w!"mathbb", .lbrace, .mvar 90, .rbrace]
  let value : NumberSet → Option (List Tok) := fun k => match k with
    | .positive => some ([.csym 123, .mvar 110, .cmd w!"in"] ++ intZ ++ [.msym 58, .mvar 110, .cmd w!"ge", .mnum 1, .csym 125])
    | .natural => some ([.csym 123, .mvar 110, .cmd w!"in"] ++ intZ ++ [.msym 58, .mvar 110, .cmd w!"ge", .mnum 0, .csym 125])
    | .positiveReals => some [.msym 40, .mnum 0, .msym 44, .cmd w!"infty", .msym 41]
    | .nonnegativeReals => some [.msym 91, .mnum 0, .msym 44, .cmd w!"infty", .msym 41]
    | _ => none
  match own with
  | [] => none
  | [(sym, _, .positive)] =>
    some ([word w!"We", word w!"write"] ++ math (sym.map (·.tok)) ++ (ph!"for the set of positive integers").map word ++ [⟨.punct 46, p, false⟩])
  | own => do
    let defs ← own.mapM fun (sym, _, k) => do some (math (sym.map (·.tok) ++ [.cmd w!"coloneqq"] ++ (← value k)))
    some ([word w!"We", word w!"write"] ++ (defs.intersperse [word w!"and"]).flatten ++ [⟨.punct 46, p, false⟩])

/-- The symbols for sets of numbers to which a sentence gives another meaning than they have, `\mathbb{N}` in `Let $\mathbb{N}$ denote the set of positive integers.` -/
def ownSets (toks : List PTok) : List Codes :=
  if !toks.any (·.tok == .cmd w!"mathbb") then [] else
  ((numberConvention toks).getD []).filterMap fun (sym, key, k) => if (numberSymbol sym).map (·.2) == some k then none else some key

/-- A sentence that only says for which sets of numbers its symbols stand, and gives all of them the meaning that they have, `Let $\mathbb{Z}$ be the set of integers.`, as `We write
$\mathbb{Z}$ for the set of integers.`, which changes nothing. `own`: the symbols to which the article gives another meaning somewhere (`ownSets`).
A sentence about `\mathbb{R}_+` stays: articles disagree about `0`, and what the sentence says is the definition. -/
def usualSets (own : List Codes) (toks : List PTok) : List PTok :=
  if !toks.any (·.tok == .cmd w!"mathbb") then toks else
  match numberConvention toks with
  | some ((sym, key, k) :: more) =>
    if ((sym, key, k) :: more).any fun (_, _, k) => k == .nonnegativeReals || k == .positiveReals then toks else
    if !((sym, key, k) :: more).all fun (s, key, k) => (numberSymbol s).map (·.2) == some k && !own.contains key then toks else
    let what : List Codes := match k with
      | .natural | .positive => ph!"the set of nonnegative integers"
      | .integers => ph!"the set of integers"
      | .rationals => ph!"the set of rational numbers"
      | .reals => ph!"the set of real numbers"
      | .complex => ph!"the set of complex numbers"
      | .nonnegativeReals => ph!"the set of nonnegative real numbers"
      | .positiveReals => ph!"the set of positive real numbers"
    let p := (toks.head?.map (·.pos)).getD 0
    flat (say p ph!"We write" ++ [fm p sym] ++ say p (ph!"for" ++ what)) ++ [period p]
  | _ => toks

/-- Whether the first formula of a sentence begins with a symbol for a set of numbers, `Let $\mathbb{N}$ be …`: only then can the sentence explain it. -/
def beginsWithSet (toks : List PTok) : Bool := match toks.dropWhile (·.tok != .mopen) with
  | _ :: t :: _ => t.tok == .cmd w!"mathbb"
  | _ => false

/-- Whether a sentence of a result says with `let`, `write`, `denote` or a word like them for which set of numbers a symbol stands. `$\mathbb{N}_0=\mathbb{N}\cup\{0\}$.` and
`The set $\mathbb{N}$ is the set of nonnegative integers.` are claims there. -/
def namesSet (toks : List PTok) : Bool :=
  beginsWithSet toks &&
    let is := items toks
    let pre := is.takeWhile (!·.isM)
    pre.any (·.isIn [w!"let", w!"write", w!"denote", w!"denoted", w!"define", w!"put"]) || (pre.any (·.isIn [w!"set"]) && !pre.any (·.isIn [w!"the"])) ||
      (is[pre.length + 1]?).any (·.isIn [w!"denotes", w!"stands"])

/-- `Let $\mathbb{N}$ denote the set of positive integers, and let $(a_n)$ be a sequence of real numbers.` as two sentences: the first one says for which set of numbers the
symbol stands, and in the second one `(a_n)` begins with `a_1`. -/
def setsFirst (toks : List PTok) : List (List PTok) :=
  if !beginsWithSet toks || (numberConvention toks).isSome then [toks] else
  let body := sentenceBody toks
  let is := items body
  let joins (i : Item) : Bool := i.isIn [[44], w!"and"]
  let front (k : Nat) : List PTok := flat ((is.take k).reverse.dropWhile joins).reverse ++ [period (posOf is)]
  let begins (i : Item) : Bool := i.isIn [w!"let", w!"fix", w!"suppose", w!"assume", w!"define", w!"set", w!"put", w!"consider", w!"write"]
  let cuts := (List.range is.length).filter fun (k : Nat) => k > 1 && (is[k]?).any begins && (is[k - 1]?).any joins
  let capital (w : Codes) : Codes := match w with | c :: r => (if 97 ≤ c && c ≤ 122 then c - 32 else c) :: r | [] => []
  match cuts.find? fun k => (numberConvention (front k)).isSome with
  | some k => [front k, flat (match is.drop k with | i :: r => say i.pos [capital i.key] ++ r | [] => []) ++ toks.drop body.length]
  | none => [toks]

/-- What symbols of the vocabulary stand for, in the words of articles: the symbols (as the lookups name them; bars around a number `|x|`, a set `|A|` and
another object `|v|`), and what a description begins with. -/
def usualWords : List (List Codes × List (List Codes)) := [
  ([w!"\\pi"], [ph!"circle number", ph!"circle constant", ph!"ratio circumference", ph!"ratio circumference circle", ph!"ratio circle's circumference", ph!"area unit disk", ph!"area unit disc",
    ph!"archimedes constant", ph!"constant pi", ph!"number pi"]),
  -- (`\pi` in front of parentheses is a factor)
  ([w!"\\pi("], []),
  ([w!"e"], [ph!"base natural logarithm", ph!"base natural logarithms", ph!"euler's number", ph!"euler number", ph!"napier's constant"]),
  ([w!"\\mathrm{i}"], [ph!"imaginary unit"]),
  ([w!"\\Gamma"], [ph!"gamma function", ph!"euler gamma function", ph!"euler's gamma function", ph!"gamma"]),
  ([w!"\\zeta"], [ph!"riemann zeta function", ph!"riemann's zeta function", ph!"zeta function", ph!"zeta"]),
  ([w!"\\emptyset", w!"\\varnothing"], [ph!"empty"]),
  ([w!"\\infty"], [ph!"infinity"]),
  ([w!"\\log"], [ph!"natural logarithm", ph!"natural logarithms", ph!"natural log", ph!"logarithm", ph!"logarithm function", ph!"natural logarithm function"]),
  ([w!"\\exp"], [ph!"exponential", ph!"exponential function", ph!"natural exponential function"]),
  ([w!"\\sin"], [ph!"sine", ph!"sine function"]), ([w!"\\cos"], [ph!"cosine", ph!"cosine function"]), ([w!"\\tan"], [ph!"tangent", ph!"tangent function"]),
  ([w!"\\cot"], [ph!"cotangent", ph!"cotangent function"]),
  ([w!"\\arcsin"], [ph!"inverse sine", ph!"arcsine", ph!"arc sine", ph!"inverse sine function", ph!"arcsine function"]),
  ([w!"\\arccos"], [ph!"inverse cosine", ph!"arccosine", ph!"arc cosine", ph!"inverse cosine function", ph!"arccosine function"]),
  ([w!"\\arctan"], [ph!"inverse tangent", ph!"arctangent", ph!"arc tangent", ph!"inverse tangent function", ph!"arctangent function"]),
  ([w!"\\sinh"], [ph!"hyperbolic sine"]), ([w!"\\cosh"], [ph!"hyperbolic cosine"]), ([w!"\\tanh"], [ph!"hyperbolic tangent"]),
  ([w!"\\gcd"], [ph!"greatest common divisor", ph!"greatest common factor", ph!"highest common factor", ph!"largest common divisor", ph!"gcd"]),
  ([w!"\\lcm"], [ph!"least common multiple", ph!"smallest common multiple", ph!"lowest common multiple", ph!"lcm"]),
  ([w!"sgn", w!"\\sgn", w!"sign"], [ph!"sign", ph!"signum", ph!"sign function", ph!"signum function", ph!"signature", ph!"parity"]),
  ([w!"\\det", w!"det"], [ph!"determinant"]), ([w!"tr"], [ph!"trace"]), ([w!"rank", w!"rk"], [ph!"rank"]), ([w!"\\dim"], [ph!"dimension"]), ([w!"\\deg"], [ph!"degree"]),
  ([w!"\\ker"], [ph!"kernel", ph!"null space", ph!"nullspace"]), ([w!"im"], [ph!"image", ph!"range"]),
  ([w!"\\Re", w!"Re"], [ph!"real part"]), ([w!"\\Im", w!"Im"], [ph!"imaginary part"]), ([w!"char"], [ph!"characteristic"]), ([w!"Z"], [ph!"center", ph!"centre"]),
  ([w!"@floor"], [ph!"floor", ph!"largest integer", ph!"greatest integer", ph!"integer part", ph!"integral part", ph!"floor function"]),
  ([w!"@ceil"], [ph!"ceiling", ph!"smallest integer", ph!"least integer", ph!"ceiling function"]),
  ([w!"@binom"], [ph!"binomial coefficient", ph!"binomial coefficients"]), ([w!"@factorial"], [ph!"factorial"]),
  ([w!"@norm"], [ph!"norm", ph!"euclidean norm", ph!"norms", ph!"given norm"]),
  ([w!"@bracket"], [ph!"lie bracket", ph!"bracket"]),
  ([w!"^{-1}"], [ph!"inverse", ph!"inverse function", ph!"inverse map", ph!"preimage", ph!"inverse image", ph!"compositional inverse"]),
  ([w!"|x|", w!"|v|"], [ph!"absolute value", ph!"absolute values", ph!"modulus", ph!"magnitude", ph!"euclidean norm", ph!"complex modulus"]),
  ([w!"|A|", w!"|v|"], [ph!"cardinality", ph!"cardinal number", ph!"number elements", ph!"number members", ph!"size", ph!"order", ph!"number vertices", ph!"number points",
    ph!"number distinct elements"])]

/-- Whether a symbol has a meaning that `agrees` knows in words. -/
def hasUsual (key : Codes) : Bool := usualWords.any (·.1.contains key) || [w!"\\mathbb{N}", w!"\\mathbb{N}_0", w!"\\mathbb{Z}", w!"\\mathbb{Q}", w!"\\mathbb{R}", w!"\\mathbb{C}",
  w!"\\mathbb{R}_{\\ge0}", w!"\\mathbb{R}_{>0}", w!"\\mathbb{R}_+"].contains key

/-- Whether a sentence says of `$n!$` what the sign means: `the product of the first $n$ positive integers`, `$n!=1\cdot2\cdots n$`, `$0!=1$`. -/
def isFactorial (formula : List PTok) (what : Items) : Bool :=
  let f : List Tok := (inside formula).map (·.tok)
  let arg := f.takeWhile (· != .msym 33)
  let dots : List Tok := [.cmd w!"cdots", .cmd w!"dots", .cmd w!"ldots", .cmd w!"dotsm", .cmd w!"dotsb"]
  let product (v : List Tok) : Bool := v.any dots.contains && [[Tok.mnum 1, Tok.mnum 2] ++ arg, [Tok.mnum 1, Tok.mnum 2, Tok.mnum 3] ++ arg].contains
    (v.filter fun t => !(dots ++ [Tok.cmd w!"cdot", Tok.cmd w!"times"]).contains t)
  let shown : List (List Tok) := (what.filterMap fun i => match i with | .mt ts => some ((inside ts).map (·.tok)) | _ => none).filter (· != [Tok.mnum 1])
  !arg.isEmpty && match f.drop (arg.length + 1) with
    | .msym 61 :: v => product v || (arg == [Tok.mnum 0] && v == [Tok.mnum 1])
    | [] => shown == [arg] && [ph!"product first" ++ [[0]] ++ ph!"positive integers", ph!"product positive integers up to" ++ [[0]], ph!"product positive integers from one to" ++ [[0]],
        ph!"product integers from one to" ++ [[0]], ph!"product numbers from one to" ++ [[0]], ph!"product integers one through" ++ [[0]],
        ph!"product positive integers less than or equal to" ++ [[0]], ph!"product positive integers not exceeding" ++ [[0]]].contains (plainWords what)
    | _ => false

/-- Whether a sentence says of `$\binom nk$` what the sign means: `the number of subsets with $k$ elements of a set with $n$ elements`, `the number of $k$-element subsets of an
$n$-element set`. -/
def isBinomial (formula : List PTok) (what : Items) : Bool :=
  let args : List Tok := ((inside formula).map (·.tok)).filter fun t => t != .lbrace && t != .rbrace
  let shown : List (List Tok) := what.filterMap fun i => match i with | .mt ts => some ((inside ts).map (·.tok)) | _ => none
  let ways : List (List Codes) := ([ph!"number ways to choose", ph!"number ways choosing", ph!"number ways to select", ph!"number ways selecting"].flatMap fun w =>
    [ph!"elements", ph!"objects", ph!"things", ph!"items"].flatMap fun o => [ph!"from", ph!"out", ph!"among"].flatMap fun f =>
      [w ++ [[0]] ++ o ++ f ++ [[0]], w ++ [[0]] ++ o ++ f ++ [[0]] ++ o, w ++ [[0]] ++ f ++ [[0]] ++ o])
  let ofSet : List (List Codes) := [ph!"with" ++ [[0]] ++ ph!"elements", [[0]] ++ ph!"element", ph!"size" ++ [[0]], ph!"cardinality" ++ [[0]], ph!"having" ++ [[0]] ++ ph!"elements"]
  let subsets : List (List Codes) := ofSet.flatMap fun k => ofSet.flatMap fun n => [ph!"number" ++ k ++ ph!"subsets" ++ n, ph!"number subsets" ++ k ++ n]
  match args with
  | [.cmd _, n, k] => shown == [[k], [n]] && (ways ++ subsets).contains (plainWords what)
  | _ => false

/-- Words for the objects that a sign is used with, `a real number $x$`, `an element $x$ of a finite set`. -/
def sortWords : List Codes := [w!"number", w!"numbers", w!"real", w!"complex", w!"matrix", w!"matrices", w!"finite", w!"vector", w!"vectors", w!"graph", w!"function", w!"map",
  w!"element", w!"elements", w!"integer", w!"integers", w!"permutation", w!"polynomial", w!"linear", w!"space", w!"operator", w!"square", w!"given", w!"subset", w!"two",
  w!"positive", w!"natural", w!"field", w!"in", w!"every", w!"each", w!"any"]

/-- Whether what a sentence says of a symbol is what the symbol means already: `the circle number` of `\pi`, `the absolute value of $x$` of `|x|`. -/
def agrees (key : Codes) (formula : List PTok) (what : Items) : Bool :=
  if key == w!"@factorial" && isFactorial formula what then true else
  if key == w!"@binom" && isBinomial formula what then true else
  let ws := plainWords what
  -- (what a quantity is of: `the absolute value of a real number $x$`, and not `the absolute value of the largest eigenvalue of $A$`)
  let ends : List Codes := [[0], [44], [59], w!"on", w!"between", w!"for", w!"over", w!"and", w!"where", w!"if", w!"when", w!"at", w!"from", w!"to", w!"with", w!"that", w!"which",
    w!"so", w!"not", w!"less", w!"greater", w!"larger", w!"smaller", w!"below", w!"above", w!"whose"]
  let whole (r : List Codes) : Bool := match r.dropWhile sortWords.contains with
    | [] => true
    | w :: _ => ends.contains w
  let value : Option (List Tok) := match what with
    | .mt ts :: _ => some ((inside ts).filter (fun t => t.tok != .lbrace && t.tok != .rbrace) |>.map (·.tok))
    | _ => none
  if let some k := numberSetOf what then (numberSymbol (match splitTop saysOf formula with | some (l, _, _) => l | none => formula)).any fun x => x.2 == k else
  (usualWords.filter (·.1.contains key)).any fun (_, ps) => ps.any fun p => starts' p ws && whole (ws.drop p.length)
  || (match key, value with
    | k, some v =>
      if k == w!"\\pi" then v.take 2 == [.mnum 3, .msym 46]
      else if k == w!"e" then v.take 2 == [.mnum 2, .msym 46]
      else if k == w!"\\log" then v.head? == some (.cmd w!"ln")
      else if k == w!"@bracket" then
        let l : List Tok := formula.map (·.tok)
        (match l with
        | .msym 91 :: a :: .msym 44 :: b :: .msym 93 :: _ => v == [a, b, a, .msym 94, .msym 45, .mnum 1, b, .msym 94, .msym 45, .mnum 1] || v == [a, b, .msym 45, b, a]
        | _ => false)
      else false
    | _, none => false)
where starts' (p ws : List Codes) : Bool := ws.take p.length == p

/-! ### The base of the logarithm -/

/-- Whether pieces name a base of logarithms other than `e`: `binary`, `base $2$`, `\log_2`. -/
def otherBase (is : Items) : Bool :=
  let isE (i : Item) : Bool := match i with | .mt ts => (bodyOf ts).map (·.tok) == [Tok.mvar 101] | i => i.key == w!"e"
  let isSub (ts : List PTok) : Bool :=
    let rec sub : List PTok → Bool
      | a :: b :: c :: r => ((a.tok == .cmd w!"log" && b.tok == .msym 95 && !(c.tok == .mvar 101 || (c.tok == .lbrace && r.head?.any (·.tok == .mvar 101)))) || a.tok == .cmd w!"lg") || sub (b :: c :: r)
      | a :: r => a.tok == .cmd w!"lg" || sub r
      | [] => false
    sub ts
  let rec go : Items → Bool
    | [] => false
    | i :: r =>
      (match i with
        | .mt ts => isSub ts
        | i => i.isIn [w!"binary", w!"decimal", w!"common", w!"dyadic"] ||
          (i.isIn [w!"base", w!"bases"] && (match r.dropWhile (·.isIn [w!"of", w!"the", w!"is", w!"equal", w!"to", w!"number", w!"always", [45], [44]]) with
            | j :: _ => !isE j && (j.isM || j.isIn [w!"two", w!"ten", w!"three", w!"b", w!"a", w!"2", w!"10", w!"3"] || j.key == [1])
            | [] => false))) || go r
  go is

/-- Whether a sentence says that logarithms have a base other than `e`, `Here $\log$ is the logarithm to the base $2$.`, `All logarithms are binary.`: the symbol
`\log` is not the natural logarithm then. Not a sentence about one logarithm (`The binary logarithm of $8$ is $3$.`), nor one about `\log_2`. -/
def logBase (ts : List PTok) : Bool :=
  let is := items (sentenceBody ts)
  let isLog (i : Item) : Bool := i.isIn [w!"logarithm", w!"logarithms", w!"log", w!"logs"]
  let bareLog (m : List PTok) : Bool := m.head?.any (·.tok == .cmd w!"log") && !(m.drop 1).head?.any (·.tok == .msym 95)
  if !(is.any fun i => isLog i || (match i with | .mt m => m.any (·.tok == .cmd w!"log") | _ => false)) then false else
  (tellings ts).any (fun t => t.how != .bound && bareLog t.formula && otherBase t.what) ||
  (let rec go : Items → Items → Bool
    | _, [] => false
    | before, i :: r =>
      (isLog i && (
        -- `All logarithms in this paper are …`, `The logarithm is taken to base …`
        (match cut [ph!"is", ph!"are", ph!"has", ph!"have", ph!"will be", ph!"being", ph!"taken"] r with
          | some (between, _, rest) => between.all (fun j => !j.isM || (match j with | .mt m => bareLog (bodyOf m) | _ => false)) && !otherBase between &&
              !before.head?.any (·.isIn [w!"binary", w!"decimal", w!"common", w!"dyadic", w!"natural", w!"of"]) && otherBase (rest.take 8)
          | none => false) ||
        -- `We use logarithms to base $2$.`, `Throughout, we use the binary logarithm.`
        ((before.take 6).any (·.isIn [w!"use", w!"using", w!"take", w!"consider", w!"write", w!"mean", w!"employ", w!"adopt", w!"with"]) && !(before.take 6).any (·.isM) &&
          (otherBase ((before.takeWhile (!·.isIn [w!"use", w!"using", w!"take", w!"consider", w!"write", w!"mean", w!"employ", w!"adopt", w!"with"])).reverse) ||
            (r.head?.any (·.isIn [w!"to", w!"in", w!"with", w!"of", w!"base"]) && otherBase (r.take 6))) &&
          !(r.head?.any (·.isIn [w!"of"]) && (r.drop 1).head?.any (·.isM))) ||
        -- `The base of the logarithm is $2$.`
        ((before.takeWhile (·.isIn [w!"the", w!"all", w!"our", w!"of", w!"every", w!"each"])).any (·.isIn [w!"of"]) &&
          (before.dropWhile (·.isIn [w!"the", w!"all", w!"our", w!"of", w!"every", w!"each"])).head?.any (·.isIn [w!"base"]) &&
          (match cut [ph!"is", ph!"equals", ph!"are"] r with
            | some (_, _, rest) => (match rest with | .mt m :: _ => (bodyOf m).map (·.tok) != [Tok.mvar 101] | j :: _ => j.isIn [w!"two", w!"ten", w!"three"] | [] => false)
            | none => false)))) ||
      go (i :: before) r
  go [] is)


/-! ### A sentence in a message -/

/-- The text of a sentence for a message, at most about 150 characters of it. -/
def quoteOf (ts : List PTok) : Codes :=
  let shown (t : Tok) : Codes := match t with
    | .word w => w
    | .punct c | .mvar c | .msym c => [c]
    | .mopen | .mclose => [36]
    | .mnum n => (Nat.toDigits 10 n).map Char.toNat
    | .cmd n => Math.cmdKey n
    | .csym c => [92, c]
    | .lbrace => [123]
    | .rbrace => [125]
    | _ => []
  let rec go : Option PTok → List PTok → Codes
    | _, [] => []
    | prev, t :: r =>
      let space : Bool := match prev with
        | none => false
        | some p =>
          if t.math && t.tok != .mopen then
            (match p.tok, t.tok with
            | .cmd n, .mvar _ => n.getLast?.any Lex.isLetter
            | .cmd n, .cmd m => n.getLast?.any Lex.isLetter && (Math.cmdKey m).head?.any Lex.isLetter
            | .word _, .word _ => true
            | _, _ => false)
          else
            (match t.tok with | .punct c => c == 40 | _ => true) && (match p.tok with | .punct c => c != 45 && c != 40 | _ => true)
      (if space then [32] else []) ++ shown t.tok ++ go (some t) r
  let all := go none ts
  if all.length ≤ 160 then all else
  let front := all.take 150
  (front.reverse.dropWhile (· != 32)).reverse ++ [8230]

/-! ### The symbols of the vocabulary that a sentence names -/

/-- The names of the vocabulary and of the article at the head of a formula that a sentence gives a meaning, as the lookups name them: `\pi` of `$\pi$`,
`\pi(` and `\pi` of `$\pi(x)$`, `|x|` (of a number), `|A|` (of a set) and `|v|` (of another object) for bars, `@norm`, `@bracket`, `^{-1}`. The words of
the description tell of what kind the objects are: `the length of the word $x$`. -/
def headKeys (formula : List PTok) (what : Items) : List Codes :=
  let l := match splitTop saysOf formula with | some (l, _, _) => l | none => formula
  let ks : List Tok := (l.map (·.tok)).filter fun t => t != .cmd w!"left" && t != .cmd w!"right" && t != .cmd w!"bigl" && t != .cmd w!"bigr" && t != .cmd w!"big"
  let said : List Codes := what.map (·.key)
  let ofList : Bool := said.any [w!"word", w!"words", w!"string", w!"strings", w!"vector", w!"vectors", w!"partition", w!"partitions", w!"tuple", w!"tuples", w!"permutation",
    w!"permutations", w!"path", w!"paths", w!"walk", w!"composition", w!"sequence", w!"index", w!"multi", w!"letters", w!"parts", w!"entries"].contains
  let bars (x : List Tok) : List Codes := match x with
    | [.mvar c] => if 65 ≤ c && c ≤ 90 then [w!"|A|", w!"|v|"] else if ofList then [w!"|v|"] else [w!"|x|", w!"|v|"]
    | [.cmd n] => if ofList then [w!"|v|"] else if Math.greekNames.contains n then [w!"|x|", w!"|v|"] else [w!"|x|", w!"|A|", w!"|v|"]
    | _ => [w!"|x|", w!"|A|", w!"|v|"]
  if let some (k, _) := numberSymbol l then [k] else
  match ks with
  | .msym 124 :: .msym 124 :: _ => [w!"@norm"]
  | .csym 124 :: _ => [w!"@norm"]
  | .msym 124 :: r => bars (r.takeWhile (· != .msym 124))
  | .cmd b :: r =>
    if b == w!"lvert" || b == w!"vert" then bars (r.takeWhile fun t => t != .cmd w!"rvert" && t != .cmd w!"vert") else
    if b == w!"lVert" || b == w!"Vert" then [w!"@norm"] else heads l
  | .msym 91 :: r => if r.contains (.msym 44) then [w!"@bracket"] else []
  | _ => heads l
where
  heads (l : List PTok) : List Codes :=
    match (Math.simplify (l.length + 1) l).bind Grammar.readFormula with
    | none => []
    | some m =>
      let rec go : Nat → MT → List Codes
        | 0, _ => []
        | f + 1, m => match m with
          | .id n => [n]
          | .tuple xs => xs.flatMap (go f)
          | .app (.sup (.id _) (.neg (.num 1))) _ | .sup (.id _) (.neg (.num 1)) => [w!"^{-1}"]
          | .app (.id n) _ => if n == w!"\\pi" then [w!"\\pi(", n] else [n]
          | _ => []
      go 8 m

/-- The names to which a sentence gives a meaning of its own by `t`, as the lookups name them (`headKeys`), if they have another one in the vocabulary
(`agrees`): not in a condition (`Let $|G|=12$.`, `Take $|x|<1$.`), nor in an equation that the sentence states of them (`Here $|x|=x$.`). -/
def Telling.keys (t : Telling) : List Codes :=
  let alone : Bool := match splitTop saysOf t.formula with
    | none => true
    | some (l, e, _) => (numberSymbol l).isSome || (l.filter fun t => t.tok != .lbrace && t.tok != .rbrace).length == 1 ||
        isDefSign e || (e.tok == .msym 61 && t.lasting)
  let ks := if alone then headKeys t.formula t.what else []
  -- (`For $0\le e\le1/2$, …`: the letter between two numbers)
  let ks := if !ks.isEmpty || t.how == .told then ks else
    t.names.filterMap fun (x, sub, applied) => if sub.isNone && !applied && hasUsual x then some x else none
  -- (`$\pi(x)$ denotes the number of primes up to $x$`: nothing about the number `\pi`)
  if ks.contains w!"\\pi(" && t.what.any (·.isIn [w!"prime", w!"primes"]) then [w!"\\pi("] else ks

/-- Whether a sentence only names a sign, or several, by what each of them means anyway: `We denote by $|x|$ the absolute value of $x$.`, `Here $n!$ denotes the product of the first $n$
positive integers.`, `As usual, $\log$ denotes the natural logarithm.` Such a sentence changes nothing. Not a symbol for a set of numbers that `varies`, and not a sentence that says more
(`…, which is at most $1$`). -/
def saysUsual (toks : List PTok) : Bool :=
  let is := items (sentenceBody toks)
  let start (ts : List PTok) : Option Nat := ts.head?.map fun (t : PTok) => t.pos
  -- (not the `$x$` of `the absolute value of a real number $x$`)
  let all := tellings toks
  let lettersIn (t : Telling) : List Codes := Natural.letters (formulaOf 0 t.formula)
  let tells := all.filter fun t => !all.any fun u => start u.formula != start t.formula && !t.what.isEmpty && t.what.all (fun i => (u.what.map (·.pos)).contains i.pos) &&
    !(lettersIn t).isEmpty && (lettersIn t).all (lettersIn u).contains
  let frame : List Codes := (placeWords.filter fun w => ![w!"assume", w!"suppose", w!"unless", w!"otherwise", w!"that"].contains w) ++ [[44], w!"let", w!"us", w!"denote", w!"denotes",
    w!"denoted", w!"by", w!"write", w!"stands", w!"stand", w!"be", w!"are", w!"use", w!"symbol", w!"notation", w!"mean", w!"means", w!"standard", w!"a", w!"an"]
  let exact (t : Telling) : Bool :=
    let ls := lettersIn t
    -- (letters of the sign, `$x$`, `$x\in\mathbb{R}$`)
    let own : Bool := t.what.all fun i => match i with
      | .mt ts => (listedIn (inside ts)).any (·.all ls.contains) || (rangedLetters (formulaOf 0 (inside ts))).any (·.1.all ls.contains)
      | _ => true
    let ws := plainWords t.what
    let behind (p : List Codes) : Bool := ws.take p.length == p && (ws.drop p.length).all fun w => [[0], [44], w!"and"].contains w || sortWords.contains w
    let shown : List Tok := (t.formula.map (·.tok)).filter fun t => t != .lbrace && t != .rbrace
    let root : Bool := match shown with
      | [.cmd c, _] => c == w!"sqrt" && [ph!"square root", ph!"nonnegative square root"].any behind
      | _ => false
    own && (root || !t.keys.isEmpty) && !(t.formula.any fun u => saysOf u.tok) && t.keys.all fun k => hasUsual k && !varies k && agrees k t.formula t.what &&
      ((numberSetOf t.what).isSome || (k == w!"@factorial" && isFactorial t.formula t.what) || (k == w!"@binom" && isBinomial t.formula t.what) ||
        (usualWords.filter (·.1.contains k)).any fun (_, ps) => ps.any behind)
  let key (i : Item) : Nat × Codes := (i.pos, i.key)
  !tells.isEmpty && tells.all exact && is.all fun i => i.isIn frame || all.any fun t => (t.what.map key).contains (key i) || match i with
    | .mt ts => (bodyOf ts).map (·.tok) == t.formula.map (·.tok)
    | _ => false

/-! ### Words that a sentence defines -/

/-- What a sentence says of a word that it defines, by the words around it: for a sentence that no form reads. -/
structure WordTelling where
  /-- The word, or the words of the name (a hyphen between two of them is the word `-`). -/
  name : List Codes
  /-- The words before it for the objects that it is said of, `function` of `A function is called increasing if …`. -/
  ofNoun : List Codes := []
  /-- The sentence says it for the article or for a part of it (`Throughout, …`, `In this article, …`). -/
  lasting : Bool := false
  /-- It names (`is called`, `we say`, `we mean`); otherwise it may be a statement with the word (`A field is …`). -/
  names : Bool := false
  /-- It says what the objects need not have (`Here, rings need not have an identity.`). -/
  loosens : Bool := false
  /-- It explains the word by the same word with another one before it (`… is called increasing if it is strictly increasing`, `By a graph we mean a finite
  graph.`). -/
  narrows : Bool := false
  /-- The words that explain it, where there are only words: `strictly increasing function`. -/
  means : List Codes := []
  /-- It recalls what the word means (`As usual, …`, `Recall that …`). -/
  recalled : Bool := false
  deriving Inhabited

/-- How many pieces at the start are a phrase that gives the sentence its place: `in this article`, `throughout the rest of the paper`, `from now on`, `unless
stated otherwise`. -/
def placeLength (is : Items) : Nat :=
  let at? (k : Nat) (ws : List Codes) : Bool := is[k]?.any (·.isIn ws)
  let texts : List Codes := [w!"paper", w!"article", w!"note", w!"notes", w!"section", w!"subsection", w!"chapter", w!"work", w!"text", w!"appendix", w!"thesis",
    w!"survey", w!"book", w!"monograph"]
  let dets : List Codes := [w!"this", w!"the", w!"our"]
  let front := at? 0 [w!"in", w!"throughout", w!"for", w!"within"]
  let says : List Codes := [w!"stated", w!"specified", w!"noted", w!"mentioned", w!"indicated", w!"said"]
  if at? 0 [w!"unless"] && ((at? 1 [w!"otherwise"] && at? 2 says) || (at? 1 says && at? 2 [w!"otherwise"])) then 3
  else if at? 0 [w!"unless"] && at? 1 [w!"explicitly"] && at? 2 says && at? 3 [w!"otherwise"] then 4 else
  if front && at? 1 dets && at? 2 texts then 3
  else if front && at? 1 dets && at? 2 [w!"present", w!"whole", w!"entire", w!"current", w!"following"] && at? 3 texts then 4
  else if front && at? 1 [w!"the"] && at? 2 [w!"rest", w!"remainder"] && at? 3 [w!"of"] && at? 4 dets && at? 5 texts then 6
  else if starts ph!"from now on" is || starts ph!"in what follows" is || starts ph!"in the sequel" is || starts ph!"in the following" is then 3
  else if at? 0 [w!"throughout", w!"henceforth", w!"hereafter", w!"hereinafter"] then 1 else 0

/-- The pieces without the phrases that give the sentence its place and the commas around them, and whether there was one. -/
def withoutPlaces : Nat → Items → Items × Bool
  | 0, is => (is, false)
  | _ + 1, [] => ([], false)
  | f + 1, i :: r =>
    let n := placeLength (i :: r)
    let m := placeLength r
    let past (k : Nat) : Items := let r' := (i :: r).drop k; if r'.head?.any (·.key == [44]) then r'.drop 1 else r'
    if n > 0 then ((withoutPlaces f (past n)).1, true)
    else if i.key == [44] && m > 0 then ((withoutPlaces f (past (m + 1))).1, true)
    else let (r', b) := withoutPlaces f r; (i :: r', b)

/-- The words of a name at the head of the pieces. -/
def nameWords (is : Items) : List Codes :=
  let ends : List Codes := [w!"of", w!"in", w!"on", w!"over", w!"for", w!"to", w!"with", w!"between", w!"at", w!"from", w!"by", w!"if", w!"iff", w!"when", w!"whenever",
    w!"provided", w!"precisely", w!"exactly", w!"and", w!"or", w!"that", w!"which", w!"whose", w!"where", w!"such", w!"as", w!"is", w!"are", w!"relative", w!"we", w!"one",
    w!"because", w!"since", w!"will", w!"shall", w!"means", w!"mean", w!"consists", w!"refers", w!"has", w!"have", w!"the", w!"a", w!"an", w!"it", w!"its", w!"not",
    w!"need", w!"does", w!"do", w!"may", w!"denotes", w!"denote", w!"be", w!"under", w!"respectively", w!"resp", w!"unless", w!"only", w!"but", w!"while", w!"satisfies",
    w!"satisfying", w!"contains", w!"having", w!"up", w!"modulo", w!"without", w!"stands"]
  let rec go : Nat → Items → List Codes
    | 0, _ => []
    | f + 1, .wd w _ :: r => if ends.contains w then [] else w :: go f r
    | f + 1, i :: r => if i.key == [45] && r.head?.any (fun j => match j with | .wd .. => true | _ => false) then [45] :: go f r else []
    | _, [] => []
  let ws := go 9 is
  let bad : List Codes := [w!"this", w!"these", w!"those", w!"so", w!"following", w!"same", w!"both", w!"above", w!"every", w!"each", w!"all", w!"any", w!"some", w!"no",
    w!"there", w!"two", w!"three", w!"other", w!"also"]
  if (ws.filter (· != [45])).length > 5 || ws.head?.any (fun w => bad.contains w || w == [45]) then [] else ws

/-- Whether a sentence says that the natural numbers begin with `1`: `Throughout, natural numbers start at $1$.`, `Natural numbers are positive.` -/
def naturalsFromOne (ts : List PTok) : Bool :=
  let all := items (sentenceBody ts)
  let (is, _) := withoutPlaces (all.length + 1) all
  let is := (after [ph!"here", ph!"we assume that", ph!"we use the convention that", ph!"we adopt the convention that", ph!"by convention", ph!"for us"] is).getD is
  let is := is.dropWhile (·.isIn [[44], w!"all", w!"our", w!"the", w!"a", w!"every", w!"by", w!"set", w!"of"])
  match after [ph!"natural numbers", ph!"natural number"] is with
  | some r =>
    -- (`The natural numbers $\mathbb{N}$ start with $1$.`)
    let r := match r with | .mt g :: r' => if (numberSymbol (bodyOf g)).any (·.1 == w!"\\mathbb{N}") then r' else r | _ => r
    (after [ph!"start", ph!"starts", ph!"begin", ph!"begins", ph!"are positive", ph!"is positive", ph!"are always positive", ph!"are assumed to be positive", ph!"are understood to be positive", ph!"are taken to be positive",
      ph!"are nonzero",
      ph!"are the positive", ph!"is a positive", ph!"we mean a positive", ph!"we mean the positive", ph!"we mean positive", ph!"do not include", ph!"do not contain",
      ph!"does not include", ph!"does not contain", ph!"exclude", ph!"excludes"] r).isSome
  | none => false

/-- The first index that a sentence gives to all sequences: `All sequences start with the index $1$.`, `Sequences are indexed by the positive integers.` -/
def sequencesBegin (ts : List PTok) : Option Nat :=
  if !ts.any (fun t => (Grammar.textWord t).any fun w => w == w!"sequences") then none else
  let all := items (sentenceBody ts)
  let (is, _) := withoutPlaces (all.length + 1) all
  let is := (after [ph!"here", ph!"we assume that", ph!"we use the convention that", ph!"we adopt the convention that", ph!"by convention", ph!"for us"] is).getD is
  let is := is.dropWhile (·.isIn [[44], w!"all", w!"our", w!"the", w!"every", w!"indices", w!"of"])
  match after [ph!"sequences"] is with
  | none => none
  | some r =>
    let says := after [ph!"start", ph!"begin", ph!"are indexed", ph!"always start", ph!"always begin", ph!"are always indexed", ph!"are understood to start", ph!"are assumed to start"] r
    match says with
    | none => none
    | some r =>
      let number (i : Item) : Option Nat := match i with
        | .mt g =>
          let ks : List Tok := (bodyOf g).map (·.tok)
          (match ks with | [.mnum k] => some k | [_, .msym 61, .mnum k] => some k | _ => none)
        | i => if i.isIn [w!"zero"] then some 0 else if i.isIn [w!"one"] then some 1 else none
      match r.filterMap number, (if (r.head?.any (·.isIn [w!"by"])) then numberSetOf (r.drop 1) else none) with
      | [k], _ => some k
      | [], some .positive => some 1
      | [], some .natural => some 0
      | _, _ => none

/-- Whether a sentence says what braces around a letter stand for: `We write $\{x\}$ for the fractional part of $x$.` -/
def tellsBraces (toks : List PTok) : Bool :=
  toks.any (·.tok == .csym 123) && (tellings toks).any fun t =>
    let l := match splitTop (fun t => t == .msym 61 || t == .cmd w!"coloneqq") t.formula with | some (l, _, _) => l | none => t.formula
    let ks : List Tok := l.map (·.tok)
    match ks with
    | [.csym 123, .mvar _, .csym 125] => true
    | [.csym 123, .cmd n, .csym 125] => isLetterCmd n
    | _ => false

/-- The words that a sentence defines, or whose objects it makes more general, with what it says of them (`WordTelling`): `An integer is called even if …`,
`We say that …`, `By a graph we mean …`, `In this article, a composite number is …`, `Here, rings need not have an identity.` `isDef`: the sentence is in a
definition, where `A set is closed if …` and `A field is a ring …` define. A sentence that recalls a word (`As usual, …`) is not one for the article. -/
def wordTellings (isDef : Bool) (ts : List PTok) : List WordTelling :=
  let adverbs : List Codes := [w!"also", w!"often", w!"usually", w!"simply", w!"sometimes", w!"commonly", w!"thus", w!"then", w!"always", w!"just", w!"tacitly"]
  let all := (items (sentenceBody ts)).filter fun i => !i.isIn adverbs
  let recalled : Bool := (all.take 6).any (·.isIn [w!"recall", w!"recalls", w!"remember", w!"usual", w!"known"])
  let (b, placed) := withoutPlaces (all.length + 1) all
  let isHere := b.head?.any (·.isIn [w!"here"])
  -- (words that only lead to the definition)
  let rec lead : Nat → Items → Items
    | 0, is => is
    | f + 1, is => match after [ph!"we recall that", ph!"recall that", ph!"as usual", ph!"here", ph!"moreover", ph!"further", ph!"furthermore", ph!"now", ph!"finally",
        ph!"first", ph!"more generally", ph!"in addition", ph!"similarly", ph!"analogously", ph!"likewise", ph!"more precisely", ph!"accordingly", ph!"by convention",
        ph!"we use the convention that", ph!"we adopt the convention that", ph!"we agree that", ph!"we assume that", [[44]], ph!"and", ph!"in general"] is with
      | some r => lead f r
      | none => is
  let b := lead 6 b
  let lasting := placed && !recalled
  let isDet (i : Item) : Bool := i.isIn [w!"a", w!"an", w!"the"]
  let dropDet (is : Items) : Items := if is.head?.any isDet then is.drop 1 else is
  let conns : List (List Codes) := [ph!"if and only if", ph!"if", ph!"iff", ph!"when", ph!"whenever", ph!"provided", ph!"in case", ph!"precisely when", ph!"precisely if",
    ph!"exactly when", ph!"exactly if", ph!"as soon as"]
  let nounOf (before : Items) : List Codes :=
    let r := before.dropWhile fun i => !i.isIn [w!"a", w!"an", w!"the", w!"every", w!"any", w!"such"]
    nameWords (r.drop 1)
  -- (`it is strictly increasing` behind `increasing`)
  let narrows (name : List Codes) (behind : Items) : Bool :=
    let ks := behind.map (·.key)
    (List.range ks.length).any fun j => j > 0 && (ks.drop j).take name.length == name &&
      (ks[j - 1]?).any fun k => k == [45] || (k.length > 4 && k.drop (k.length - 2) == w!"ly")
  -- (`a finite simple graph` behind `graph`)
  let another (name : List Codes) (behind : Items) : Bool :=
    let ws := nameWords (dropDet behind)
    ws.length > name.length && ws.drop (ws.length - name.length) == name
  let words (behind : Items) : List Codes :=
    let r := dropDet behind
    if r.all fun i => i.key == [45] || i.key == [44] || (match i with | .wd .. => true | _ => false) then r.map (·.key) else []
  let make (name ofNoun : List Codes) (behind : Items) (names : Bool) : List WordTelling :=
    if name.isEmpty || !(names || lasting || isDef) then [] else
      [{ name, ofNoun, lasting, names, narrows := narrows name behind || another name behind, means := words behind, recalled }]
  -- `Here, rings need not have …`
  let loose : Option (Items × List Codes × Items) := cut [ph!"need not", ph!"do not need to", ph!"does not need to", ph!"do not necessarily", ph!"does not necessarily",
    ph!"are not necessarily", ph!"is not necessarily", ph!"are allowed to", ph!"is allowed to", ph!"may"] b
  let open_ : Option (Items × List Codes × Items) := cut [ph!"are not assumed to", ph!"is not assumed to", ph!"are not required to", ph!"is not required to",
    ph!"are not supposed to", ph!"is not supposed to"] b
  let whole (before : Items) : List Codes := let ws := nameWords (dropDet before); if ws.length == (dropDet before).length then ws else []
  let general (name : List Codes) : List WordTelling := if name.isEmpty then [] else [{ name, lasting, loosens := true, recalled }]
  match after [ph!"we do not assume that", ph!"we do not require that", ph!"we do not suppose that", ph!"it is not assumed that", ph!"we do not demand that"] b with
  | some r => general (nameWords (dropDet r))
  | none =>
  match open_ with
  | some (before, _, _) => general (whole before)
  | none =>
  match (if placed || isHere then loose else none) with
  | some (before, _, _) => general (whole before)
  | none =>
  -- (`Rings need not have an identity.`: a convention or a fact, so that the word is only to be compared)
  let bare : List Codes := match loose with
    | some (before, _, _) => if before.head?.any isDet then [] else whole before
    | none => []
  if bare.length == 1 || (bare.length == 2 && bare.getLast? == some w!"spaces") then [{ name := bare, recalled }] else
  -- `By a graph we mean …`
  match (after [ph!"by"] b).bind (cut [ph!"we mean", ph!"we shall mean", ph!"we will mean", ph!"we understand", ph!"we shall understand", ph!"we will understand",
      ph!"one means", ph!"is meant", ph!"we refer to"]) with
  | some (before, _, behind) => make (nameWords (dropDet before)) [] behind true
  | none =>
  -- `We call an integer $n$ even if …`
  match after [ph!"we call", ph!"we shall call", ph!"we will call", ph!"let us call", ph!"one calls"] b with
  | some r =>
    let (object, behind) := match cut conns r with | some (o, _, c) => (o, c) | none => (r, [])
    let k := (object.reverse.takeWhile (!·.isM)).length
    if k < object.length then make (nameWords (dropDet (object.drop (object.length - k)))) (nounOf object) behind true else
    (match object.getLast? with
    | some (.wd w _) => if object.length < 2 then [] else make [w] (nounOf object.dropLast) behind true
    | _ => [])
  | none =>
  -- `We say that $x$ is even if …`
  match after [ph!"we say that", ph!"we shall say that", ph!"we will say that", ph!"one says that", ph!"we say"] b with
  | some r => (match cut [ph!"is", ph!"are"] r with
    | some (before, _, behind) => make (nameWords (dropDet behind)) (nounOf before) (((cut conns behind).map (·.2.2)).getD []) true
    | none => [])
  | none =>
  -- `… is called even if …`
  match cut [ph!"is said to be", ph!"are said to be", ph!"be said to be", ph!"is called", ph!"are called", ph!"be called", ph!"is termed", ph!"are termed", ph!"is named",
      ph!"are named", ph!"is known as", ph!"are known as", ph!"is referred to as", ph!"are referred to as"] b with
  | some (before, _, behind) => make (nameWords (dropDet behind)) (nounOf before) (((cut conns behind).map (·.2.2)).getD before) true
  | none =>
  -- `The word even means …`, `Increasing means strictly increasing.`
  let b' := match after [ph!"the word", ph!"the words", ph!"the term", ph!"the terms", ph!"the adjective", ph!"the expression", ph!"we use the word", ph!"we use the term"] b with
    | some r => (r, true)
    | none => (b, false)
  let front := nameWords (dropDet b'.1)
  let rest := (dropDet b'.1).drop front.length
  let says := after [ph!"means", ph!"mean", ph!"will mean", ph!"shall mean", ph!"will always mean", ph!"is defined to be", ph!"are defined to be", ph!"is defined as",
    ph!"are defined as", ph!"is understood to be", ph!"stands for", ph!"refers to", ph!"for", ph!"to mean"] rest
  match (if front.isEmpty then none else says) with
  | some behind => if starts ph!"for" rest && !b'.2 then [] else make front [] behind true
  | none =>
  if !(isDef || lasting) || front.isEmpty then [] else
  -- `A set is closed if …`
  let withIf : Option (Items × List Codes × Items) := (cut [ph!"is", ph!"are"] b).filter fun (_, _, behind) =>
    let name := nameWords (dropDet behind)
    !name.isEmpty && (after conns ((dropDet behind).drop name.length)).isSome
  match withIf with
  | some (before, _, behind) => make (nameWords (dropDet behind)) (nounOf before) (((cut conns behind).map (·.2.2)).getD []) false
  | none =>
  -- `The center of a group $G$ is the set …`, `A field is a commutative ring …`
  let isThe := b.head?.any (·.isIn [w!"the"])
  let direct := after [ph!"is a", ph!"is an", ph!"is the", ph!"are the", ph!"is one of", ph!"is any", ph!"consists of", ph!"are"] rest
  let fits : Bool := match rest with
    | i :: _ => if direct.isSome then !isThe else
        (i.isIn [w!"of", w!"in", w!"on", w!"between", w!"over", w!"for", w!"from", w!"to"] || (i.isM && b.head?.any (·.isIn [w!"a", w!"an"]))) &&
          (cut [ph!"is a", ph!"is an", ph!"is the", ph!"are the", ph!"is any", ph!"consists of", ph!"is one of"] rest).isSome
    | [] => false
  if fits then make front [] rest false else []

/-- Whether the sentence gives the mark as an operation on the letter: it says of which letter the object is (`Let $T^*$ be the
adjoint of $T$`), or defines the name with a letter that it introduces. `wide`: in the running text or a definition, where the
name is for the rest of the article. -/
def operates (wide : Bool) (ts : List PTok) (n : Intro) : Bool :=
  let x := letterOf n.name
  let fs := formulas ts
  let inOne (m : List PTok) : Bool := alone x (m.length + 1) m
  fs.any (fun (w, m) => [w!"of", w!"for", w!"to"].contains w && (match atom m with | some (_, nm, []) => letterOf nm == x | _ => false)) ||
  (n.defined && (introducedLetters ts).contains x) ||
  (wide && ((n.before.any fun (w, m) => [w!"for", w!"given", w!"every", w!"all", w!"each", w!"any"].contains w && inOne m) ||
    (n.defined && fs.any (inOne ·.2))))

def isWide (s : Sentence) : Bool := match s.ctx.kind with | .text => true | .result k => k == w!"definition" | .proof => false

/-- The marked names that a formula defines by their values: `$\hat C(u,v)\coloneqq u+v-1+C(1-u,1-v)$`. -/
def valueNames : Nat → List PTok → List PTok
  | 0, _ => []
  | f + 1, ts => match splitTop (· == .cmd w!"coloneqq") ts with
    | none => []
    | some (l, _, r) =>
      (match l with
        | t :: o :: _ => if isFused t && o.tok == .msym 40 && l.getLast?.any (·.tok == .msym 41) then [t] else []
        | _ => []) ++ valueNames f r

/-- The marks that a sentence defines as operations with a formula: `For $x\in\mathbb{R}$, let $x^+\coloneqq\max\{x,0\}$.`, `We write $x^+$ for $\max\{x,0\}$.` -/
def operationsOf (s : Sentence) : List Codes :=
  if !hasMark s.toks then [] else
  let ts := fuse (fun _ => true) (s.toks.length + 1) s.toks
  let byValues : List Codes := (formulas ts).flatMap fun x => (valueNames (x.2.length + 1) x.2).filterMap fun t => match t.tok with
    | .cmd n => some n
    | _ => none
  (((introduced ts).filter (·.defined)).map (·.name) ++ byValues).filterMap fun n =>
    if !isPrimed n && (formulas ts).any (fun x => alone (letterOf n) (x.2.length + 1) x.2) then some (markOf n)
    else none

/-- The marks that the article defines as operations with a formula, in its running text or in a definition. -/
def operations (ss : List Sentence) : List Codes := (ss.flatMap fun s => if isWide s then operationsOf s else []).eraseDups

/-- The marks that a result or a proof defines so in the words of a notation, `We write $x^+$ for $\max\{x,0\}$. Then $3^+=3$.`, each with the environment and its key. A definition,
`Let $x^*\coloneqq x+1$.`, gives a name there. -/
def ownOperations (ss : List Sentence) : List (Nat × Codes × List Codes) := ss.filterMap fun s =>
  if isWide s || !hasMark s.toks || s.toks.any isDefSign || !has [w!"write", w!"denote"] (items s.toks) then none else
  match operationsOf s with
  | [] => none
  | ms => some (s.ctx.env, s.ctx.key, ms)

/-! ### The pass -/

/-- What the sentences so far have introduced: the names for the rest of the article, and those of each result (with its key,
for its proof). -/
structure Names where
  wide : List Codes := []
  own : List (Nat × Codes × List Codes) := []

/-- The sentences of an article with each marked name that it introduces as one token. -/
def names (ss : List Sentence) : List Sentence :=
  if !ss.any (hasMark ·.toks) then ss else
  let use := ss.foldl (fun u s => useOf s.toks u) {}
  let wideOps := operations ss
  let ownOps := ownOperations ss
  let step (acc : List Sentence × Names) (s : Sentence) : List Sentence × Names :=
    let (out, n) := acc
    let ops := if ownOps.isEmpty then wideOps else
      wideOps ++ ownOps.flatMap fun (e, k, ms) => if e == s.ctx.env || (s.ctx.kind == .proof && s.ctx.proves == k) then ms else []
    let ts := if hasMark s.toks then fuse (fun _ => true) (s.toks.length + 1) s.toks else []
    -- (the letters that the text before the sentence introduces, for its own place in the article)
    let bound (x : Codes) : Bool := out.any fun t => (isWide t || t.ctx.env == s.ctx.env || (s.ctx.kind == .proof && s.ctx.proves == t.ctx.key)) &&
      (introducedLetters t.toks).contains x
    let new := ((introduced ts).filter fun n =>
      let x := letterOf n.name
      if isPrimed n.name then use.free (Math.markBase n.name) && !(n.supposed && bound x && use.isFunction x)
      else !ops.contains (markOf n.name) && !operates (isWide s) ts n && !(n.supposed && bound x)).map (·.name)
    let n : Names := if new.isEmpty then n else if isWide s then { n with wide := new ++ n.wide } else
      { n with own := (s.ctx.env, s.ctx.key, new) :: n.own }
    let mine := n.wide ++ n.own.flatMap fun (e, k, xs) => if e == s.ctx.env || (s.ctx.kind == .proof && s.ctx.proves == k) then xs else []
    let s' := if mine.isEmpty || !hasMark s.toks then s else { s with toks := fuse mine.contains (s.toks.length + 1) s.toks }
    (s' :: out, n)
  (ss.foldl step ([], {})).1.reverse

/-- The tokens that a marked name stands for: `x`, `^`, `*`. -/
def unfused (n : Codes) : List PTok :=
  let b := Math.markBase n
  let m := n.drop b.length
  let p (t : Tok) : PTok := ⟨t, 0, true⟩
  let ofName (g : Codes) : Tok := match g with | [c] => .mvar c | 92 :: g => .cmd g | g => .cmd g
  let base : List PTok := match b.span (· != 123) with
    | (g, 123 :: inner) => [p (.cmd g), p .lbrace, p (ofName inner.dropLast), p .rbrace]
    | _ => [p (ofName b)]
  let sign (c : Nat) : PTok := if Lex.isDigit c then p (.mnum (c - 48)) else p (.msym c)
  base ++ (match m with
    | h :: 92 :: g => [sign h, p (.cmd g)]
    | h :: 123 :: g => sign h :: p .lbrace :: (g.dropLast.map sign ++ [p .rbrace])
    | m => m.map sign)

end Marks

/-! ## Words that a reading passes over

A sentence is read as a whole or not at all, but some of its words may state nothing that a claim has: a reason in words (`Since the function is constant,`),
an informal statement before `that is`, the digits after `\approx`. The claims are made without them, and the reports list them. This part finds the words
that a reading may have passed over, and writes the sentence without them. `Compile.compileNoted` reads this shorter sentence too: the words are passed over
if it gives the same claims. -/

namespace Passed
open Flex Natural

/-- Words of a sentence that its reading may have passed over. -/
structure Part where
  /-- Their place in the source. -/
  start : Nat
  stop : Nat
  /-- The results that they cite. -/
  cites : List Codes
  /-- The sentence without them, or the sentences. -/
  without : List Items
  /-- Of words that others say again (`$A$, that is, $B$`): the sentence with these words alone. -/
  alone : Option Items := none
  /-- Whether they state something, and are listed. The other ones are looked at for what they cite. -/
  listed : Bool := true
  deriving Inhabited

/-- Whether a formula states something in a way that the grammar reads, or is a display. No reason in words has one. -/
def states (i : Item) : Bool := match i with
  | .mt ts => !ts.head?.any (·.tok == .mopen) ||
    let b := bodyOf ts
    match (Math.simplify (b.length + 1) b).bind Grammar.readFormula with
    | some (.chain _ _) | some (.land _ _) | some (.lor _ _) | some (.limp _ _) | some (.liff _ _) | some (.lnot _) | some (.quant ..) => true
    | _ => false
  | _ => false

/-- What a phrase can stand behind without being a part of it: a comma, or a word that joins it to the text before it. -/
def joining : List Codes := [[44], [59], w!"and", w!"but", w!"that", w!"then", w!"hence", w!"thus", w!"therefore", w!"so", w!"now", w!"moreover", w!"also",
  w!"furthermore", w!"consequently", w!"indeed", w!"finally", w!"here", w!"again", w!"similarly", w!"conversely", w!"however", w!"further"]

/-- The places of the pieces where `p` holds, of a piece and of those behind it. -/
def placesOf (p : Item → Items → Bool) : Nat → Items → List Nat
  | _, [] => []
  | n, i :: r => if p i r then n :: placesOf p (n + 1) r else placesOf p (n + 1) r

/-- The labels in the pieces. -/
def labels (is : Items) : List Codes := (is.filterMap fun i => match i with
  | .ot p => (match p.tok with | .ref .ref l | .ref .eqref l => some l | _ => none)
  | _ => none).eraseDups

/-- The words of a citation, `Lemma~\ref{l} and \eqref{e}`. -/
def isCited (is : Items) : Bool := !(labels is).isEmpty && is.all fun i => match i with
  | .wd w _ => [w!"lemma", w!"lemmas", w!"theorem", w!"theorems", w!"corollary", w!"proposition", w!"propositions", w!"equation", w!"equations", w!"section",
      w!"claim", w!"fact", w!"observation", w!"definition", w!"remark", w!"and"].contains w
  | .ot p => (match p.tok with | .ref _ _ => true | .punct c => [44, 40, 41].contains c | _ => false)
  | .mt _ => false

/-- The sentence without its pieces from `i` up to `j`: a phrase that a comma, a word or the end of the sentence closes. -/
def cutOut (is : Items) (i j : Nat) : Items :=
  let a := is.take i
  let b := is.drop j
  -- (`$A$, which holds since WORDS`)
  let a := match cutLast [ph!", which holds", ph!", which is true", ph!", which follows"] a with | some (x, _, []) => x | _ => a
  if b.isEmpty then dropCommaEnd a
  else if a.getLast?.all (·.isIn joining) then a ++ dropComma b else a ++ b

/-- Where words that begin at `i` may end, the farthest place first: at one of the words `stops` or at the end, before a formula that states something. -/
def ends (is : Items) (i : Nat) (stops : List Codes) : List Nat :=
  let n := ((List.range is.length).find? fun k => i ≤ k && (is[k]?).any states).getD (is.length + 1)
  ((List.range n).filter fun k => i + 2 ≤ k && (is[k]?).all (·.isIn stops)).reverse

/-- Where words that end at `i` may begin, the farthest place first: at the start or behind a joining word, with no formula between that states something. -/
def begins (is : Items) (i : Nat) : List Nat :=
  (List.range i).filter fun j => (j == 0 || (is[j - 1]?).any (·.isIn joining)) && !((is.take i).drop j).any states

/-- Phrases that begin a reason that is no clause: `in view of the positivity of $a$`. -/
def reasonOf : List (List Codes) := [ph!"because of", ph!"due to", ph!"thanks to", ph!"owing to", ph!"in view of", ph!"by virtue of", ph!"in light of"]

/-- `as we have seen for $f$`, `as is well known`: words that point to the text and state nothing. -/
def pointsBack (r : Items) : Bool :=
  has [w!"seen", w!"saw", w!"see", w!"sees", w!"shown", w!"showed", w!"proved", w!"proven", w!"noted", w!"mentioned", w!"observed", w!"known", w!"claimed",
    w!"desired", w!"stated", w!"required", w!"remarked", w!"explained", w!"expected", w!"wanted", w!"announced", w!"needed"] r &&
  !has [w!"that", w!"from", w!"by", w!"since", w!"because"] r

/-- Nouns and participles of a phrase that says what is used or done, and nothing of an object: `By the definition of $f$,`, `By the triangle inequality for
$d$,`, `Comparing $a$ and $b$`. -/
def usedWords : List Codes :=
  (Grammar.wShowing.filter fun w => ![w!"symmetry", w!"duality", w!"continuity", w!"monotonicity", w!"convexity", w!"concavity", w!"linearity", w!"compactness",
    w!"reciprocity", w!"representation", w!"representations", w!"decomposition"].contains w) ++ (Grammar.wWorking.filter (· != w!"using")) ++
  [w!"notation", w!"notations", w!"convention", w!"conventions", w!"choices", w!"case", w!"cases", w!"section", w!"methods", w!"rules", w!"laws", w!"axiom",
    w!"axioms", w!"division", w!"addition", w!"subtraction", w!"letting", w!"setting"]

/-- Whether a phrase says something of an object of the text: a part of it has a formula, a noun, and no word of `usedWords`. -/
def saysOf (r : Items) : Bool :=
  let small : List Codes := [w!"the", w!"a", w!"an", w!"of", w!"on", w!"in", w!"for", w!"to", w!"at", w!"with", w!"its", w!"our", w!"this", w!"that", w!"and"]
  let rec go : Nat → Items → Bool
    | 0, _ => false
    | f + 1, r =>
      let q := r.takeWhile fun i => !i.isIn [[44], w!"and"]
      let rest := r.drop (q.length + 1)
      (q.any (·.isM) && q.any (fun i => match i with | .wd w _ => !small.contains w | _ => false) && !has usedWords q) || (!rest.isEmpty && go f rest)
  go (r.length + 1) r

/-- The place of the pieces from `i` up to `j` in the source, without the words in front of them that join them to the text or cite a result. -/
def placeOf (is : Items) (stop i j : Nat) : Nat × Nat :=
  let rec lead : Nat → Nat → Nat
    | 0, i => i
    | f + 1, i =>
      if i + 1 < j && (is[i]?).any (·.isIn joining) then lead f (i + 1) else
      if !(is[i]?).any (·.key == w!"by") then i else
      match (List.range j).find? fun k => i < k && ((is[k]?).any (·.key == [44]) || (is[k + 1]?).any (·.isIn [w!"since", w!"because", w!"as"])) with
      | some k => if isCited ((is.take k).drop (i + 1)) then lead f (k + 1) else i
      | none => i
  let at' (i : Nat) : Nat := ((is[i]?).map (·.pos)).getD stop
  (at' (lead 6 i), at' (if i + 1 < j && (is[j - 1]?).any (·.key == [44]) then j - 1 else j))

/-- The part from `i` up to `j`. -/
def part (is : Items) (stop i j : Nat) (without : List Items) (alone : Option Items := none) (listed : Bool := true) : Part :=
  let (a, b) := placeOf is stop i j
  { start := a, stop := b, cites := labels ((is.take j).drop i), without, alone, listed }

/-- Reasons: `Since WORDS, $B$`, `$B$ because WORDS`, `In view of WORDS, $B$`, `By WORDS, $B$`, `With WORDS, $B$`. -/
def reasons (is : Items) (stop : Nat) : List (List Part) :=
  let clause : List Codes := [[44], [59], w!"and", w!"so", w!"hence", w!"thus", w!"we", w!"it", w!"there", w!"one"]
  let phrase : List Codes := [[44], [59], w!"we", w!"it", w!"there", w!"one"]
  let begin (x : Item) (r : Items) : Bool := x.isIn [w!"since", w!"because", w!"by", w!"with"] || (x.key == w!"as" && asReason r) ||
    (x.isIn [w!"due", w!"thanks", w!"owing", w!"in"] && reasonOf.any (starts · (x :: r)))
  (placesOf begin 0 is).filterMap fun i => do
    let x ← is[i]?
    let r := is.drop i
    let free : Bool := i == 0 || (is[i - 1]?).any (·.isIn joining)
    match reasonOf.find? (starts · r) with
    | some w => some ((ends is (i + w.length) phrase).filterMap fun j =>
        let q := (is.take j).drop (i + w.length)
        if saysOf q || !(labels q).isEmpty then some (part is stop i j [cutOut is i j] none (saysOf q)) else none)
    | none =>
      if x.isIn [w!"since", w!"because", w!"as"] then
        -- (`By Lemma~\ref{l} and since WORDS, $B$`)
        let i' : Nat := if !(1 ≤ i && (is[i - 1]?).any (·.key == w!"and")) then i else
          match (List.range (i - 1)).reverse.find? fun k => (is[k]?).any (·.key == w!"by") with
          | some k => if isCited ((is.take (i - 1)).drop (k + 1)) then k else i
          | none => i
        some ((ends is (i + 1) clause).filterMap fun j =>
          let q := (is.take j).drop (i + 1)
          if x.key == w!"as" && pointsBack q then none else some (part is stop i' j [cutOut is i' j]))
      else if x.isIn [w!"by", w!"with"] && free then
        let more := (ends is (i + 1) phrase).filterMap fun j =>
          let q := (is.take j).drop (i + 1)
          if saysOf q then some (part is stop i j [cutOut is i j]) else none
        some more
      -- (`Lemma~\ref{l} with $m=1$ gives $B$`)
      else if x.key == w!"with" && 1 ≤ i && !(labels ((is[i - 1]?).toList)).isEmpty then
        match r with
        | _ :: .mt ts :: _ => some [{ part is stop i (i + 2) [is.take i ++ is.drop (i + 2)] with listed := isStatement ts }]
        | _ => none
      else none

/-- `The positivity of $a$ gives $B$`, `Continuity of $f$ shows that $B$`, and in a proof `WORDS, so $B$`. -/
def fronts (inProof : Bool) (is : Items) (stop : Nat) : List (List Part) :=
  (placesOf (fun x _ => x.isIn [w!"gives", w!"give", w!"yields", w!"shows", w!"show"] || (inProof && x.key == w!"so")) 0 is).filterMap fun i => do
    let x ← is[i]?
    let r := is.drop (i + 1)
    if x.key == w!"so" then
      if i < 2 || !(is[i - 1]?).any (·.isIn [[44], [59], w!"and"]) then none
      let b := dropComma ((after [ph!"that"] r).getD r)
      some ((begins is (i - 1)).filterMap fun j =>
        if (((is.take (i - 1)).drop j).filter fun y => match y with | .wd _ _ => true | _ => false).length < 3 then none else
        some (part is stop j (i - 1) [is.take j ++ b]))
    else
      let b ← if x.isIn [w!"shows", w!"show"] then (after [ph!"that"] r).map dropComma else if r.head?.any (·.isM) then some r else none
      some ((begins is i).filterMap fun j =>
        if saysOf ((is.take i).drop j) then some (part is stop j i [is.take j ++ b]) else none)

/-- `For $t=1$, $B$`, and `For the WORDS, whose WORDS, $B$`. -/
def topics (is : Items) (stop : Nat) : List (List Part) :=
  let first := (List.range is.length).find? fun i => !(is[i]?).any (·.isIn joining)
  match first with
  | none => []
  | some i => match is.drop i with
    | f :: .mt ts :: c :: _ =>
      let value : Bool := match bodyOf ts with
        | x :: e :: n => e.tok == .msym 61 && (match x.tok with | .mvar _ | .cmd _ => true | _ => false) && n.all fun t => match t.tok with | .mnum _ => true | _ => false
        | _ => false
      if f.key == w!"for" && c.key == [44] && value then [[part is stop i (i + 2) [is.take i ++ is.drop (i + 3)]]] else []
    | f :: t :: r =>
      if f.key != w!"for" || t.key != w!"the" then [] else
      let j := i + 2 + (r.takeWhile fun y => match y with | .wd _ _ => true | _ => false).length
      match is.drop j with
      | c :: w :: r' =>
        if c.key != [44] || !w.isIn [w!"whose", w!"which", w!"where"] then [] else
        let k := j + 2 + (r'.takeWhile fun y => match y with | .wd _ _ => true | _ => false).length
        if (is[k]?).any (·.key == [44]) then [[part is stop (j + 1) k [is.take j ++ is.drop k]]] else []
      | _ => []
    | _ => []

/-- `$x=\frac23\approx0.67$`: the digits. -/
def digits (is : Items) (stop : Nat) : List (List Part) :=
  let approx (x : Item) : Bool := match x with | .mt ts => ts.any (·.tok == .cmd w!"approx") | _ => false
  (placesOf (fun x _ => approx x) 0 is).flatMap fun i => match (is[i]? : Option Item) with
    | some (.mt ts) =>
      (List.range ts.length).filterMap fun k =>
        if (ts[k]?).any (·.tok == .cmd w!"approx") then
          let n := ((ts.drop (k + 1)).takeWhile fun t => match t.tok with
            | .mnum _ | .msym 46 | .cmd [108, 100, 111, 116, 115] | .cmd [100, 111, 116, 115] => true
            | _ => false).length
          if n == 0 then none else
          let at' (j : Nat) : Nat := ((ts[j]?).map (·.pos)).getD stop
          some [{ start := at' k, stop := at' (k + 1 + n), cites := [], without := [is.take i ++ [.mt (ts.take k ++ ts.drop (k + 1 + n))] ++ is.drop (i + 1)] }]
        else none
    | _ => []

/-- `WORDS, that is, $B$`: what `$B$` restates. -/
def restated (defining : Bool) (is : Items) (stop : Nat) : List (List Part) :=
  if (placesOf (fun x r => (x.key == w!"that" && r.head?.any (·.key == w!"is")) || (x.key == w!"i" && r.head?.any (·.key == [46]))) 0 is).isEmpty then [] else
  let written := is
  let is := match thatIsStep is with | [[s]] => s | _ => is
  (placesOf (fun x r => starts ph!", that is ," (x :: r)) 0 is).filterMap fun i => do
    if i == 0 then none
    let a := is.take i
    -- (the end of the words as they are written, also in front of `(i.e.,`)
    let last ← a.getLast?
    let part (is : Items) (j i : Nat) (without : List Items) (alone : Option Items) : Part :=
      { part is stop j i without alone with stop := ((written.dropWhile (·.pos ≤ last.pos)).head?.map (·.pos)).getD stop }
    let r := is.drop (i + 4)
    if r.isEmpty then none
    let known := (List.range i).filter fun j => (is[j]?).any (·.isIn joining)
    let one : List Part := match restatedPart (defining || has [w!"called", w!"call", w!"say", w!"said"] is) is with
      | some p => if p.old.isEmpty || p.new.isEmpty then [] else
          let j := (a.findIdx? fun x => some x.pos == p.old.head?.map (·.pos)).getD 0
          [part is j i [p.before ++ p.new ++ p.rest] (some (p.before ++ p.old ++ p.rest))]
      | none => []
    -- (`Let $f\colon A\to B$ be tame, that is, $B$`, `There is an element $x$ of $A$ that is large, that is, $B$`: what stays of the words before)
    let split : List Part := (restatedStep { defining } is).filterMap fun ss => do
      let kept := (ss.flatten.map (·.pos))
      let gone := (List.range i).filter fun j => (is[j]?).any fun x => !kept.contains x.pos
      let j ← gone.head?
      let k ← gone.getLast?
      if j == 0 || k + 1 != i || gone.length != i - j then none else some (part is j i ss (some a))
    -- (`if $A$, that is, if $B$`)
    let again (j : Nat) : Items := match is[j - 1]?, r with
      | some x, y :: r' => if 0 < j && x.key == y.key && !x.isIn [[44]] then r' else r
      | _, _ => r
    let opening : List Codes := [w!"if", w!"when", w!"whenever", w!"with", w!"since", w!"because", w!"have"]
    let inner := (List.range i).filter fun j => 0 < j && (known.contains (j - 1) || (is[j - 1]?).any (·.isIn opening))
    let whole : Part := part is 0 i [r] (some a)
    some (one ++ [whole] ++ split ++ (inner.filter (fun j => !(is.take j).all (·.isIn joining))).map fun j => part is j i [is.take j ++ again j] (some a))

/-- The words of a sentence that its reading may have passed over: for each place where they may stand, the parts that they may be, the largest first. -/
def parts (inProof defining : Bool) (stop : Nat) (toks : List PTok) : List (List Part) :=
  let is := items (sentenceBody toks)
  let stop := match toks.getLast? with | some t => if t.tok == .punct 46 then t.pos else stop | none => stop
  (reasons is stop ++ fronts inProof is stop ++ topics is stop ++ digits is stop ++ restated defining is stop).filter (!·.isEmpty)

end Passed

end Leanify
