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
second statement says nothing of `x`. The name becomes one token (`Math.isOwnName`), which the formula parser reads as before. -/

/-- The key of a name that `atom` has found (`x`, `\gamma`, `\bar{x}`), and its letter. -/
def atomKeys (own : List PTok) (nm : Codes) : Codes × Codes :=
  (if nm.length == 1 then nm else 92 :: nm,
    (own.findSome? fun t => match t.tok with | .mvar c => some [c] | .cmd n => if Math.greekNames.contains n then some (92 :: n) else none | _ => none).getD [])

/-- The index of a name as its key has it: a number or one letter. -/
def indexKey (g : List PTok) : Option Codes :=
  let digits := g.filterMap fun t => match t.tok with | .mnum d => some (48 + d) | _ => none
  if !g.isEmpty && digits.length == g.length then some digits else match g with
    | [t] => (match t.tok with
      | .mvar c => some [c]
      | .cmd n => if Math.greekNames.contains n then some (92 :: n) else none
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

/-- The tokens of a sentence with each name of the article that has an index or an accent (`names`) as one token, also with those that a phrase of the
sentence introduces beside the letter alone (`there is $x_0\in A$ such that every $x\in A$ …`), and so with the letter of each family in front of its index
(`heads`) where the sentence has the same letter alone. -/
def ownNames (names heads : List Codes) (ts : List PTok) : List PTok :=
  -- (the letters that stand alone: `x`, not the `x` of `x_0` or of `\bar x`)
  let rec alone : Nat → List PTok → List Codes
    | 0, _ | _, [] => []
    | f + 1, t :: r => match atom (t :: r) with
      | some (own, nm, rest) => (if own.length == 1 && !rest.head?.any (·.tok == .msym 95) then [(atomKeys own nm).1] else []) ++ alone f rest
      | none => alone f r
  let bare := (alone (ts.length + 1) ts).eraseDups
  let names := names ++ if bare.isEmpty then [] else
    (phraseFormulas (items ts)).flatMap fun q => ((introducedNames q.1.length (bodyOf q.1)).filter (bare.contains ·.2)).map (·.1)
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
        if bare.contains letter && heads.contains k && rest.head?.any (·.tok == .msym 95) then { t with tok := .cmd ([64, 59] ++ k) } :: go f rest else own ++ go f rest
      | none => t :: go f r
  go (ts.length + 1) ts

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

/-- The letters that a sentence introduces, by the rules for marked names: `For $x\in\mathbb{R}$`, `Let $a\in A$`. -/
def introducedLetters (ts : List PTok) : List Codes :=
  (formulas ts).flatMap fun (w, m) =>
    if introducers.contains w && (splitTop (fun t => t == .cmd w!"coloneqq") m).isNone then lettersOf m else []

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
$n\ge1$.` -/
def givesMeaning (ts : List PTok) (key : Codes) : Bool :=
  let words : List Codes := [w!"let", w!"fix", w!"take", w!"choose", w!"pick", w!"put", w!"set", w!"define", w!"write"]
  let given : List (Codes × Option Codes) := ((formulas ts).foldl (fun (on, out) (w, m) =>
    let equation : Bool := m.any fun t => t.tok == .msym 61 || isDefSign t
    let on := words.contains w || (on && (w.isEmpty || w == w!"and" || (w == w!"by" && equation)))
    (on, if on then out ++ symbolsOf m else out)) (false, [])).2
  given.any fun (x, s) => key == x || match s with
    | some [] => key.take (x.length + 1) == x ++ [95] && key.length > x.length + 1 && (key.drop (x.length + 1)).all fun c => 48 ≤ c && c ≤ 57
    | some ds => key == x ++ [95] ++ ds
    | none => false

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

/-- The marks that the article defines as operations with a formula, in its running text or in a definition: `For $x\in\mathbb{R}$, let
$x^+\coloneqq\max\{x,0\}$.`, `We write $x^+$ for $\max\{x,0\}$.` -/
def operations (ss : List Sentence) : List Codes :=
  (ss.flatMap fun s =>
    if !isWide s || !hasMark s.toks then [] else
    let ts := fuse (fun _ => true) (s.toks.length + 1) s.toks
    let byValues : List Codes := (formulas ts).flatMap fun x => (valueNames (x.2.length + 1) x.2).filterMap fun t => match t.tok with
      | .cmd n => some n
      | _ => none
    (((introduced ts).filter (·.defined)).map (·.name) ++ byValues).filterMap fun n =>
      if !isPrimed n && (formulas ts).any (fun x => alone (letterOf n) (x.2.length + 1) x.2) then some (markOf n)
      else none).eraseDups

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
  let ops := operations ss
  let step (acc : List Sentence × Names) (s : Sentence) : List Sentence × Names :=
    let (out, n) := acc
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
end Leanify
