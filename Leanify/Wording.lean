import Leanify.Grammar

/-!
# Other wordings of a sentence

Functions from a sentence to other sentences, which are read instead of it where it has no
reading of its own. They work on tokens: `segs` splits a sentence into its words and its
formulas. A wording is matched from the first token of the sentence to the last one, so that
nothing the author wrote is lost.
-/

namespace Leanify

namespace Flex

/-- Signs of relations with a stroke, `$d\nmid n$`, and those that say `not equal` too, `$A\subsetneq B$`. -/
def strokedSigns : List Codes := [w!"nmid", w!"divides", w!"nleq", w!"ngeq", w!"nless", w!"ngtr", w!"nsubseteq", w!"nsupseteq", w!"subsetneq", w!"subsetneqq", w!"varsubsetneq", w!"varsubsetneqq",
  w!"supsetneq", w!"supsetneqq", w!"varsupsetneq", w!"varsupsetneqq", w!"subseteqq", w!"supseteqq", w!"nsim", w!"ncong"]

def isW (p : PTok) (w : Codes) : Bool :=
  match p.tok with | .word v => !p.math && Grammar.lower v == w | _ => false
def isWs (p : PTok) (ws : List Codes) : Bool := ws.any (isW p)
def W (pos : Nat) (w : Codes) : PTok := ⟨.word w, pos, false⟩
def comma (pos : Nat) : PTok := ⟨.punct 44, pos, false⟩
/-- What stands before the first `, so` of a sentence, as a sentence of its own. The first argument: the tokens before, the last one first. -/
def beforeSo : List PTok → List PTok → Option (List PTok)
  | before, a :: b :: rest =>
    if !a.math && a.tok == .punct 44 && isW b w!"so" then some (before.reverse ++ [⟨.punct 46, a.pos, false⟩]) else beforeSo (a :: before) (b :: rest)
  | _, _ => none
def period (pos : Nat) : PTok := ⟨.punct 46, pos, false⟩
def isP (p : PTok) (c : Nat) : Bool := !p.math && p.tok == .punct c

structure SegSt where
  out : List (Bool × List PTok) := []
  cur : List PTok := []
  mode : Nat := 0
  env : Codes := []

def segStep (s : SegSt) (t : PTok) : SegSt :=
  -- (a function, computed where a formula begins, and not once more for every token)
  let flush (_ : Unit) : List (Bool × List PTok) := if s.cur.isEmpty then s.out else (false, s.cur.reverse) :: s.out
  match s.mode with
  | 0 =>
    match t.tok with
    | .mopen => { out := flush (), cur := [t], mode := 1 }
    | .begin e =>
      if Lex.wDisplayEnvs.contains e then { out := flush (), cur := [t], mode := 2, env := e }
      else { s with cur := t :: s.cur }
    | _ => { s with cur := t :: s.cur }
  | 1 =>
    if t.tok == .mclose then { out := (true, (t :: s.cur).reverse) :: s.out }
    else { s with cur := t :: s.cur }
  | _ =>
    if t.tok == .finish s.env then { out := (true, (t :: s.cur).reverse) :: s.out }
    else { s with cur := t :: s.cur }

/-- The stretches of words and the formulas of a sentence, in order. -/
def segs (ts : List PTok) : List (Bool × List PTok) :=
  let s := ts.foldl segStep {}
  (if s.cur.isEmpty then s.out else (s.mode != 0, s.cur.reverse) :: s.out).reverse

def unsegs (ss : List (Bool × List PTok)) : List PTok := ss.foldr (fun s acc => s.2 ++ acc) []

/-- The punctuation at the end of a formula or a display is that of the sentence, wherever the author has written it: `If \[x>1,\] then` is
`If \[x>1\], then`, and `Then $x>1.$` is `Then $x>1$.` A period only at the end of the sentence. -/
def punctuationOut (ts : List PTok) : List PTok :=
  let ss := segs ts
  let one (s : Bool × List PTok) (next : Option PTok) : List PTok :=
    match s.1, s.2.reverse with
    | true, c :: body =>
      -- (labels and spaces after the punctuation, and the end of the rows inside, `x<0.\end{aligned}\]`)
      let after := body.takeWhile fun p => match p.tok with
        | .ref .label _ => true
        | .cmd n => [w!"quad", w!"qquad", w!"notag", w!"nonumber"].contains n
        | .finish e => [w!"aligned", w!"gathered", w!"split"].contains e
        | _ => false
      match body.drop after.length with
      | p :: r =>
        let sign : Option Nat := match p.tok with
          | .msym 44 => some 44
          | .msym 59 => some 59
          | .msym 46 => if next.isNone then some 46 else none
          | _ => none
        (match sign with
        | some k => if r.length < 2 then s.2 else
            r.reverse ++ after.reverse ++ [c] ++ (if next.any (isP · k) then [] else [⟨.punct k, c.pos, false⟩])
        | none => s.2)
      | [] => s.2
    | _, _ => s.2
  ((ss.zip ((ss.drop 1).map (·.2.head?) ++ [none])).map fun (s, next) => one s next).flatten

def isDefSign (p : PTok) : Bool := p.tok == .cmd w!"coloneqq"
def hasDef (seg : List PTok) : Bool := seg.any isDefSign

def dropLast {α : Type} (l : List α) : List α := l.take (l.length - 1)

def inner (m : List PTok) : List PTok := m.filter fun p => p.tok != .mopen && p.tok != .mclose

def symKey (t : PTok) : Codes := match t.tok with | .cmd n => Math.cmdKey n | .mvar c => [c] | _ => []

/-! ### Letters of numbers and letters of functions

A letter with words and no noun (`Let $n$ be odd.`, `every positive $x$`) is a number, where the letter is one that numbers have or the words are of numbers
alone. -/

/-- A letter without its marks, its index and its accent: `x` for `x'`, `x_1` and `\hat{x}`. -/
def letterBase (v : Codes) : Codes :=
  let b := Math.markBase v
  let inner := (b.dropWhile (· != 123)).drop 1
  if inner.isEmpty then b else inner.filter (· != 125)

/-- The letters that authors give to functions. -/
def functionLetter (v : Codes) : Bool :=
  match letterBase v with
  | [c] => ([102, 103, 104, 117, 118, 119, 70, 71, 72] : List Nat).contains c
  | 92 :: g => [w!"phi", w!"varphi", w!"psi", w!"Phi", w!"Psi"].contains g
  | _ => false

/-- Whether a letter `v` with the words `ws`, which fit a number, is one without doubt: `x`, `K` and `\varepsilon` are, `f`, `T` and `\mu` are not
(`Let $f$ be odd.`), unless the words themselves are of numbers alone (`for all sufficiently large $T$`). -/
def numberLetter (ws : List Codes) (v : Codes) : Bool :=
  let says (l : List Codes) : Bool := ws.any l.contains
  let ofIntegers : Bool := says [w!"prime", w!"composite", w!"squarefree", w!"coprime", w!"divisible"]
  says [w!"irrational", w!"sufficiently", w!"small", w!"large"] || (ws.contains w!"real" && !functionLetter v) ||
  match letterBase v with
  | [c] =>
    -- (`u`, `v` and `w` are functions as well: `Let $u$ be positive.`)
    if 97 ≤ c && c ≤ 122 then !functionLetter v || ((ofIntegers || says [w!"real", w!"rational"]) && 117 ≤ c)
    else ([75, 77, 78] : List Nat).contains c || (c == 67 && !ofIntegers && !says [w!"even", w!"odd"])
  | 92 :: g => g == w!"ell" || (!ofIntegers && !says [w!"even", w!"odd"] &&
      [w!"alpha", w!"beta", w!"gamma", w!"delta", w!"epsilon", w!"varepsilon", w!"zeta", w!"eta", w!"theta", w!"vartheta", w!"kappa",
        w!"lambda", w!"xi", w!"rho", w!"varrho", w!"sigma", w!"tau"].contains g)
  | _ => false

/-- The formula that the tokens start with (`$…$`), and the tokens after it. -/
def mathAt : List PTok → Option (List PTok × List PTok)
  | o :: rest =>
    if o.tok != .mopen then none else
    let body := rest.takeWhile (·.tok != .mclose)
    if body.length == rest.length then none else some (body, rest.drop (body.length + 1))
  | [] => none

/-- The tokens after the words `ws` that they start with. -/
def afterWords : List Codes → List PTok → Option (List PTok)
  | [], ts => some ts
  | w :: ws, t :: ts => if isW t w then afterWords ws ts else none
  | _ :: _, [] => none

/-- Words that a noun in apposition to a formula does not have (`letDenote`). -/
def apposStops : List Codes :=
  [w!"of", w!"in", w!"on", w!"for", w!"with", w!"to", w!"from", w!"over", w!"at", w!"by", w!"under",
   w!"between", w!"least", w!"smallest", w!"largest", w!"greatest", w!"minimal", w!"maximal",
   w!"first", w!"last", w!"unique", w!"only", w!"such", w!"that", w!"which", w!"some", w!"any"]

/-- Words that a name does not have: with them the clause says more than a name. -/
def notInName : List Codes :=
  [w!"if", w!"iff", w!"when", w!"whenever", w!"such", w!"provided", w!"where", w!"which", w!"that",
   w!"whose", w!"satisfying", w!"then", w!"is", w!"are", w!"satisfies", w!"has", w!"have", w!"with"]

/-! ### One definition in other words

Articles say one definition in many ways: `Consider the function $h(x)=x^4+1$.`, `Let $h$ be the
function on $\mathbb{R}$ given by $h(x)=x^4+1$.`, `For $a>0$, define $f_a\colon\mathbb{R}\to\mathbb{R}$
by $f_a(x)=ax^2$.`, `Put $S_n=\sum_{k=1}^nk$ for each integer $n\ge1$.` Each of them is read as the
sentence `For BINDERS, define $f(x)\coloneqq e$.` with the same formulas. Nothing is guessed: the
sentence is matched from its first token to its last one, and with a word left over it has no
such reading. The noun that names the object (`the energy`) is not read, as in `letDenote`. -/

/-- The words of a stretch in lower case, with its commas and hyphens; nothing else is in it. -/
def plainOf (ts : List PTok) : Option (List Codes) := ts.mapM fun p => match p.tok with
  | .word w => if p.math then none else some (Grammar.lower w)
  | .punct 44 => some [44]
  | .punct 45 => some [45]
  | _ => none

/-- How much deeper in brackets a formula is after a token: `(1, 0)`, `(0, 1)` or `(0, 0)`. -/
def bracketStep (t : Tok) : Nat × Nat := match t with
  | .lbrace | .msym 40 | .msym 91 | .csym 123 | .begin _ => (1, 0)
  | .rbrace | .msym 41 | .msym 93 | .csym 125 | .finish _ => (0, 1)
  | _ => (0, 0)

/-- The tokens of a formula with whether each stands outside all brackets. -/
def withTop : Nat → List PTok → List (PTok × Bool)
  | _, [] => []
  | d, t :: rest =>
    let s := bracketStep t.tok
    (t, d == 0 && s == (0, 0)) :: withTop (d + s.1 - s.2) rest

/-- The pieces of a display with words in it (`x^2\ge x\quad\text{for every integer }x`): its words (`true`), as words of the sentence, and the formulas
between them. Words inside brackets belong to their formula. -/
def textPieces : Nat → Nat → List PTok → List PTok → List (Bool × List PTok)
  | 0, _, acc, ts => [(false, acc.reverse ++ ts)]
  | _ + 1, _, acc, [] => [(false, acc.reverse)]
  | f + 1, d, acc, t :: ts =>
    let on (_ : Unit) : List (Bool × List PTok) := let s := bracketStep t.tok; textPieces f (d + s.1 - s.2) (t :: acc) ts
    if d != 0 || t.tok != .cmd w!"text" then on () else
    let ws := (ts.drop 1).takeWhile fun p => match p.tok with | .word _ | .punct _ => true | _ => false
    let after := ts.drop (ws.length + 1)
    if ws.isEmpty || !(ts.head?.any (·.tok == .lbrace)) || !(after.head?.any (·.tok == .rbrace)) then on () else
    (false, acc.reverse) :: (true, ws.map fun p => { p with math := false }) :: textPieces f 0 [] (after.drop 1)

/-- A wide space in a display, and any space. -/
def isWide (p : PTok) : Bool := p.tok == .cmd w!"quad" || p.tok == .cmd w!"qquad"
def isSpacing (p : PTok) : Bool := isWide p || match p.tok with | .csym c => [32, 33, 44, 58, 59].contains c | _ => false

def trimSpaces (ts : List PTok) : List PTok := ((ts.dropWhile isSpacing).reverse.dropWhile isSpacing).reverse

/-- The parts of a formula between the tokens with `p` that stand outside brackets. -/
def partsTop (p : PTok → Bool) : Nat → List PTok → List PTok → List (List PTok)
  | _, acc, [] => [acc.reverse]
  | d, acc, t :: ts =>
    if d == 0 && p t then acc.reverse :: partsTop p 0 [] ts else
    let s := bracketStep t.tok
    partsTop p (d + s.1 - s.2) (t :: acc) ts

/-- The inside of parentheses around all of the tokens. -/
def insideParens (ts : List PTok) : Option (List PTok) := match ts.head?, ts.getLast? with
  | some o, some c =>
    let inner := (ts.drop 1).dropLast
    let closed := inner.foldl (fun (acc : Nat × Bool) t => let s := bracketStep t.tok; (acc.1 + s.1 - s.2, acc.2 && acc.1 + s.1 ≥ s.2)) (0, true)
    if o.tok == .msym 40 && c.tok == .msym 41 && ts.length > 2 && closed == (0, true) then some inner else none
  | _, _ => none

/-- The signs `&` of a row: behind a comma and before a further `&` they part two formulas as a wide space does (`x&\le x^2,&&x>2`), and elsewhere they
say nothing. -/
def columnSpaces : Nat → Bool → List (PTok × Bool) → List PTok
  | 0, _, ts => ts.map (·.1)
  | _ + 1, _, [] => []
  | f + 1, apart, (p, top) :: rest =>
    let sign (q : PTok × Bool) : Bool := q.2 && q.1.tok == .msym 38
    if !sign (p, top) then p :: columnSpaces f ((top && p.tok == .msym 44) || (apart && isSpacing p)) rest
    else if apart || rest.head?.any sign then ⟨.cmd w!"qquad", p.pos, true⟩ :: columnSpaces f false (rest.dropWhile sign)
    else columnSpaces f false rest

/-- The body of a display of one row, its labels, and what opens and closes it. -/
def displayBody (seg : List PTok) : Option (PTok × List PTok × List PTok × PTok) := do
  let o ← seg.head?
  let c ← seg.getLast?
  let isLabel (p : PTok) : Bool := match p.tok with | .ref .label _ => true | _ => false
  let isRow (t : Tok) : Bool := match t with
    | .csym 92 => true
    | .begin e => [w!"aligned", w!"alignedat", w!"gathered", w!"split", w!"array", w!"multlined"].contains e
    | _ => false
  if !(match o.tok with | .begin _ => true | _ => false) || seg.length < 3 then none
  let inner := (seg.drop 1).dropLast
  let top := withTop 0 (inner.filter (!isLabel ·))
  if top.any fun (p, t) => (t && p.tok == .csym 92) || (match p.tok with | .begin e => isRow (.begin e) | .mopen | .mclose => true | _ => false) then none
  some (o, columnSpaces (top.length + 1) false top, inner.filter isLabel, c)

/-- The letters over which a formula ranges, `x` of `x\in A` and `x>0`, with whether it says so by a membership. -/
def rangeOf (ts : List PTok) : List Codes × Bool :=
  match (Math.simplify (ts.length + 1) ts).bind Grammar.binderMath with
  | some (vs, _) => (vs, ts.any (·.tok == .cmd w!"in"))
  | none => ([], false)

/-- The ranges in a formula, `x\in A` and `y>0` of `x\in A,\ y>0`; `x,y\in A` is one. -/
def rangeParts (ts : List PTok) : List (List PTok) :=
  if !(rangeOf ts).1.isEmpty then [ts] else ((partsTop (·.tok == .msym 44) 0 [] ts).map trimSpaces).filter (!·.isEmpty)

/-- What a display says after its formulas. -/
inductive DisplayEnd where
  /-- Words and the formulas between them: `\text{for all }x>0\text{ and }y>0`. -/
  | words (ps : List (Bool × List PTok))
  /-- `\forall x>0,\ \forall y>0` (`all`), `(x\in A,\ y>0)` after a wide space: over what the statement ranges. -/
  | ranges (all : Bool) (rs : List (List PTok))
  /-- Nothing. -/
  | none
  deriving Inhabited

def DisplayEnd.isNone : DisplayEnd → Bool | .none => true | _ => false

/-- A display of one row: its formulas side by side, and what stands after them. -/
def displaySides (seg : List PTok) : Option (List (List PTok) × DisplayEnd) := do
  let (_, body, _, _) ← displayBody seg
  let stripped (ts : List PTok) : List PTok := (trimSpaces ts).reverse.dropWhile (fun p => p.tok == .msym 44 || isWide p) |>.reverse
  match textPieces (body.length + 1) 0 [] body with
  | [] => none
  | (_, first) :: rest =>
    let sides := ((partsTop isWide 0 [] first).map trimSpaces).filter (!·.isEmpty)
    if !rest.isEmpty then
      -- (each formula between words is one)
      let rest := (rest.map fun (w, ts) => (w, if w then ts else trimSpaces ts)).filter fun (_, ts) => !ts.isEmpty
      if rest.any fun (w, ts) => !w && ts.any (fun p => isWide p || p.tok == .cmd w!"forall") then none
      some (sides, .words rest)
    else
    match sides.reverse with
    | q :: more@(_ :: _) =>
      if q.head?.any (·.tok == .cmd w!"forall") then
        some (more.reverse, .ranges true (((partsTop (·.tok == .cmd w!"forall") 0 [] q).map stripped).filter (!·.isEmpty)))
      -- (`(x\ge0),` at the end of a row)
      else match insideParens (stripped q) with
        | some inner => if hasTopRelation inner then some (more.reverse, .ranges false (rangeParts inner)) else none
        | none => some (sides, .none)
    | [] => none
    | _ => some (sides, .none)
where
  hasTopRelation (ts : List PTok) : Bool := (withTop 0 ts).any fun (p, top) => top && match p.tok with
    | .msym c => [60, 61, 62].contains c
    | .cmd n => [w!"in", w!"le", w!"ge", w!"leq", w!"geq", w!"leqslant", w!"geqslant", w!"ne", w!"neq", w!"subset", w!"subseteq", w!"notin"].contains n || strokedSigns.contains n
    | _ => false

/-- The words that stand first behind the formulas of a display, in lower case. -/
def DisplayEnd.opening : DisplayEnd → List Codes
  | .words ((true, ws) :: _) => ws.filterMap fun p => match p.tok with | .word w => some (Grammar.lower w) | _ => Option.none
  | _ => []

/-- The words of an arrow between two statements. -/
def arrowWords (t : Tok) : Option (List Codes) := match t with
  | .cmd n =>
    if [w!"iff", w!"Leftrightarrow", w!"Longleftrightarrow"].contains n then some [w!"if", w!"and", w!"only", w!"if"]
    else if [w!"implies", w!"Rightarrow", w!"Longrightarrow"].contains n then some [w!"implies"] else none
  | _ => none

/-- The inside of a formula with the arrows between its statements as words of the sentence: `b>2\iff c>3` is `b>2$ if and only if $c>3`. None where it has no
arrow, or a side that says nothing (`X_n\Rightarrow N(0,1)`). -/
def arrowsAsWords (ts : List PTok) : Option (List PTok) := do
  let says (q : List PTok) : Bool := (withTop 0 q).any fun (p, top) => top && match p.tok with
    | .msym c => [60, 61, 62].contains c
    | .cmd n => [w!"in", w!"notin", w!"le", w!"ge", w!"leq", w!"geq", w!"leqslant", w!"geqslant", w!"ne", w!"neq", w!"equiv", w!"sim", w!"simeq", w!"cong",
        w!"approx", w!"subset", w!"subseteq", w!"supset", w!"supseteq", w!"to", w!"mid", w!"ll", w!"gg", w!"prec", w!"succ", w!"preceq", w!"succeq", w!"neg",
        w!"lnot", w!"forall", w!"exists"].contains n || strokedSigns.contains n
    | _ => false
  let sides := partsTop (fun p => (arrowWords p.tok).isSome) 0 [] ts
  if sides.length < 2 || !sides.all says then none
  some ((withTop 0 ts).flatMap fun (p, top) => match (if top then arrowWords p.tok else none) with
    | some ws => ⟨.mclose, p.pos, true⟩ :: ws.map (W p.pos) ++ [⟨.mopen, p.pos, true⟩]
    | none => [p])

/-- Whether an implication stands behind other statements, with a wide space between them: in `x>0,\qquad y>0\implies xy>0` the comma may stand for `and`.
Not in `x>0;\qquad y>0\implies xy>0`. -/
def arrowBehind (sides : List (List PTok)) : Bool :=
  let implied (q : List PTok) : Bool := (withTop 0 q).any fun (p, top) => top && arrowWords p.tok == some [w!"implies"]
  match sides.findIdx? fun q => (arrowsAsWords q).isSome with
  | some (k + 1) => (sides[k + 1]?).any implied && !((sides[k]?).bind (·.getLast?)).any (·.tok == .msym 59)
  | _ => false

/-- The parts of a formula, a row or a display of one row between its wide spaces, up to the words in it. -/
def wideParts (seg : List PTok) : List (List PTok) := match displaySides seg with
  | some (sides, _) => sides
  | none => ((partsTop isWide 0 [] (inner seg)).map trimSpaces).filter (!·.isEmpty)

/-- Whether these are the words `and`, `or`, `and that`. -/
def joinWords (ws : List PTok) : Bool :=
  [[w!"and"], [w!"or"], [w!"and", w!"that"], [w!"or", w!"that"]].contains (ws.filterMap fun p => match p.tok with | .word w => some (Grammar.lower w) | _ => none)

/-- Whether `and` or `or` stands between the formulas of a display without a wide space, `A\iff B\text{ and }C`: it parts them no more than an arrow does. -/
def tightJoin (seg : List PTok) : Bool :=
  (List.range seg.length).any fun i =>
    let ws := (seg.drop (i + 2)).takeWhile fun p => match p.tok with | .word _ => true | _ => false
    (seg[i]?).any (·.tok == .cmd w!"text") && (seg[i + 1]?).any (·.tok == .lbrace) && (seg[i + 2 + ws.length]?).any (·.tok == .rbrace) && joinWords ws &&
      !(i > 0 && (seg[i - 1]?).any isWide) && !(seg[i + 3 + ws.length]?).any isWide

/-- A display of one row as a piece of the sentence: the words in it are words of the sentence, and its formulas are formulas of the line, with the commas
between them. `\[x^2\ge x\quad\text{for all }x\ge1\]` and `\[x^2\ge x\quad\forall x\ge1\]` are `$x^2\ge x$ for all $x\ge1$`, `\[x^2\ge x\qquad(x\ge1)\]` is
`$x^2\ge x$ for $x\ge1$`, and `\[x>0,\qquad y>0\quad\text{if }z>0\]` is `$x>0$, $y>0$ if $z>0$`. A label stays in the first formula. A display with a
formula alone at the end that may be a condition or one more statement (`\[φ,\qquad x>0\]`) has no other form, unless `bare` says what it is: the range of the
formulas before it, or one more statement (`some false`). Nor has a display of several formulas with `or` before the last one: it does not say what the cases
are. `every`: the range introduces its letters, `for all $x\in A$`. An arrow beside `\text{ and }` is a word too, so that the statements group as in the line:
`\[C\iff A\text{ and }B\]` is `$C$ if and only if $A$ and $B$`. -/
def displayAsText (seg : List PTok) (bare : Option Bool := none) (every : Bool := false) : Option (List PTok) := do
  let (o, _, labels, c) ← displayBody seg
  let (sides, last) ← displaySides seg
  if sides.isEmpty && !labels.isEmpty then none
  if sides.length > 1 && last.opening.head? == some w!"or" then none
  let posOf (ts : List PTok) : Nat := (ts.head?.map (·.pos)).getD o.pos
  -- (the place behind a formula: a note about words that are passed over names the text up to it)
  let endOf (ts : List PTok) : Nat := match ts.getLast? with
    | some p => ((seg.find? fun q => q.pos > p.pos).map (·.pos)).getD (p.pos + 1)
    | none => o.pos
  let ps : List (Bool × List PTok) := match last with | .words ps => if tightJoin seg then ps else [] | _ => []
  -- (`and` or `or` at this place in the words, and not between two ranges)
  let joins (k : Nat) : Bool := (ps[k]?).any (fun (w, ws) => w && joinWords ws) &&
    !(ps.take k).any fun (w, ws) => w && ws.any fun p => match p.tok with | .word w => Grammar.lower w == w!"for" | _ => false
  let formula (first : Bool) (ts : List PTok) (arrows : Bool := false) : List PTok :=
    let own := (ts.reverse.dropWhile fun p => p.tok == .msym 44 || p.tok == .msym 59 || isWide p).reverse
    let own := if arrows then (arrowsAsWords own).getD own else own
    if own.isEmpty then [] else ⟨.mopen, if first then o.pos else posOf own, true⟩ :: own ++ (if first then labels else []) ++ [⟨.mclose, endOf own, true⟩]
  let signOf (ts : List PTok) : List PTok := match ts.getLast? with
    | some p => (match p.tok with | .msym 44 => [⟨.punct 44, p.pos, false⟩] | .msym 59 => [⟨.punct 59, p.pos, false⟩] | _ => [])
    | none => []
  -- (`φ,\qquad x\in A`: the range of the statement)
  let (sides, last) : List (List PTok) × DisplayEnd := match last, sides.reverse with
    | .none, q :: q' :: r =>
      let parts := rangeParts q
      if bare != some false && !parts.isEmpty && parts.all fun p => (rangeOf p).2 || (bare.isSome && !(rangeOf p).1.isEmpty) then
        ((q' :: r).reverse, .ranges false parts) else (sides, last)
    | _, _ => (sides, last)
  if bare.isNone && last.isNone && (sides.drop 1).any fun q => (rangeParts q).any fun p => !(rangeOf p).1.isEmpty then none
  let opening : List PTok := match last with | .words ((true, ws) :: _) => ws | _ => []
  let n := sides.length
  -- (`A;\qquad B\quad\text{implies}\quad C`: the semicolon ends the first statement)
  let implies : Bool := match last with
    | .words ps => ps.any fun (w, ws) => w && ws.any fun p => (Grammar.textWord p).any [w!"implies", w!"imply"].contains
    | _ => false
  let between (i : Nat) (pos : Nat) : PTok := if implies && ((sides[i - 1]?).bind (·.getLast?)).any (·.tok == .msym 59) then ⟨.punct 59, pos, false⟩ else comma pos
  let front := sides.zipIdx.flatMap fun (q, i) => (if i == 0 then [] else if i + 1 == n && last.isNone then [W (posOf q) w!"and"] else [between i (posOf q)]) ++ formula (i == 0) q (i + 1 == n && joins 0)
  -- (the comma before a range in signs, `φ,\qquad(x\in A)`, parts nothing)
  let gap : List PTok := match sides.getLast?, last with
    | some q, .ranges .. => if n > 1 || bare.isSome then [] else signOf q
    | some q, _ => if opening.head?.any (isP · 44) then [] else signOf q
    | none, _ => []
  match last with
  | .none => some front
  | .words ps => some (front ++ gap ++ ps.zipIdx.flatMap fun ((w, ts), j) =>
      if w then ts else formula false ts ((j > 0 && joins (j - 1)) || joins (j + 1)) ++ signOf ts)
  | .ranges all rs => some (front ++ gap ++ rs.zipIdx.flatMap fun (r, i) =>
      (if i == 0 then [W c.pos w!"for"] else if i + 1 == rs.length then [W c.pos w!"and"] else [comma c.pos]) ++
        (if all || every then [W c.pos w!"all"] else []) ++ formula false r)

/-- Whether a formula of a display is a range in parentheses, `(x\ge0)`. -/
def rangeInParens (q : List PTok) : Bool :=
  let q := (q.reverse.dropWhile fun p => isWide p || match p.tok with | .msym c => [44, 46, 59].contains c | _ => false).reverse
  match insideParens q with
  | some inner => let ps := rangeParts inner; !ps.isEmpty && ps.all fun p => !(rangeOf p).1.isEmpty
  | none => false

/-- What stands at the end of a row. -/
inductive RowEnd where
  /-- Nothing but the formulas. -/
  | nothing
  /-- A range about these letters: `\text{for }x>0`, `(x\in A)`, or a formula alone behind a wide space (`bare`), `,\qquad x>0`. -/
  | range (vs : List Codes) (bare : Bool)
  /-- A condition or another side, `\text{if }x>0`. -/
  | link
  /-- Other words. -/
  | words
  deriving DecidableEq

/-- Words that begin a condition or another side. -/
def linkWords : List Codes := [w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"only", w!"exactly", w!"precisely", w!"assuming", w!"once",
  w!"implies"]

/-- What stands at the end of the row `seg`, and how many formulas before it. -/
def rowEnd (seg : List PTok) : Option (RowEnd × List (List PTok)) := (displaySides seg).map fun (sides, last) => match last with
  | .words ps =>
    let ws := last.opening
    if ws.head? == some w!"for" then
      let parts := (ps.filter (!·.1)).flatMap fun p => rangeParts p.2
      (.range (parts.flatMap fun p => (rangeOf p).1) false, sides)
    else (if ws.head?.any linkWords.contains then .link else .words, sides)
  | .ranges _ rs => (.range ((rs.flatMap rangeParts).flatMap fun p => (rangeOf p).1) false, sides)
  | .none => match sides.reverse with
    | q :: more@(_ :: _) =>
      let rs := (rangeParts q).map rangeOf
      if rs.isEmpty || rs.any (·.1.isEmpty) then (.nothing, sides) else (.range (rs.flatMap (·.1)) true, more.reverse)
    | _ => (.nothing, sides)

/-- The rows of a display, each as a display of one row. A row that begins with a relation or a sign (`&=2x`, `&+y`), or that has no relation, goes on with
the formula before it, where nothing stands behind that one. An environment inside that holds the rows (`\[\begin{aligned}…\end{aligned}\]`) is taken off.
None where the display holds rows in another way. -/
def displayRows (seg : List PTok) : List (List PTok) := (do
  let o ← seg.head?
  let c ← seg.getLast?
  if !(match o.tok with | .begin _ => true | _ => false) || seg.length < 3 then none
  let isLabel (p : PTok) : Bool := match p.tok with | .ref .label _ => true | _ => false
  let isSign (p : PTok) : Bool := isSpacing p || [Tok.msym 44, .msym 46, .msym 59].contains p.tok
  let body := (seg.drop 1).dropLast
  let body : List PTok := match body.filter (!isLabel ·) with
    | b :: rest => (match b.tok with
      | .begin e =>
        let i := rest.findIdx fun (p : PTok) => p.tok == Tok.finish e
        if [w!"aligned", w!"gathered", w!"split"].contains e && i < rest.length && (rest.drop (i + 1)).all isSign then
          body.filter isLabel ++ rest.take i ++ rest.drop (i + 1) else body
      | _ => body)
    | [] => body
  if body.any fun p => match p.tok with
      | .begin e => [w!"aligned", w!"alignedat", w!"gathered", w!"split", w!"array", w!"multlined"].contains e
      | .mopen | .mclose => true
      | _ => false then none
  let rows : List (List PTok) := (partsTop (fun p => p.tok == Tok.csym 92) 0 [] body).filter fun r => r.any fun p => !(isLabel p || isSign p || p.tok == Tok.msym 38)
  let related (r : List PTok) : Bool := (withTop 0 r).any fun (p, top) => top && isRelation p.tok
  let goesOn (r : List PTok) : Bool :=
    let r : List PTok := r.dropWhile fun p => isLabel p || isSpacing p
    let first : Option Tok := (r.find? fun p => !(isLabel p || isSpacing p || p.tok == Tok.msym 38)).map PTok.tok
    first.any (fun t => isRelation t || [Tok.msym 43, .cmd w!"cdot", .cmd w!"times", .cmd w!"cup", .cmd w!"cap"].contains t) ||
      (first == some (Tok.msym 45) && r.head?.any fun (p : PTok) => p.tok == Tok.msym 38) || (!related r && !r.any fun (p : PTok) => p.tok == Tok.cmd w!"text")
  let shaped (r : List PTok) : List PTok :=
    let own : List PTok := columnSpaces (r.length + 1) false (withTop 0 r)
    { o with pos := (own.head?.map PTok.pos).getD o.pos } :: own ++ [{ c with pos := (own.getLast?.map PTok.pos).getD c.pos }]
  let bare (r : List PTok) : Bool := match rowEnd (shaped r) with | some (.nothing, [_]) => true | _ => false
  let joined : List (List PTok) := rows.foldl (fun (acc : List (List PTok)) (r : List PTok) => match acc with
    | p :: before => if goesOn r && bare p then ((p.reverse.dropWhile fun t => isLabel t || isSign t).reverse ++ p.filter isLabel ++ r) :: before else r :: acc
    | [] => [r]) []
  some (joined.reverse.map shaped) : Option (List (List PTok))).getD []
where
  isRelation (t : Tok) : Bool := match t with
    | .msym c => [60, 61, 62].contains c
    | .cmd n => [w!"in", w!"notin", w!"le", w!"ge", w!"leq", w!"geq", w!"leqslant", w!"geqslant", w!"ne", w!"neq", w!"equiv", w!"sim", w!"simeq", w!"cong",
        w!"approx", w!"subset", w!"subseteq", w!"supset", w!"supseteq", w!"to", w!"mapsto", w!"iff", w!"implies", w!"Rightarrow", w!"Leftrightarrow",
        w!"mid", w!"ll", w!"gg", w!"coloneqq"].contains n || strokedSigns.contains n
    | _ => false

/-- A sentence with its displays in the line (`displayAsText`), each row for itself: for questions about the words, which may stand in a display,
`\[x^2>1\quad\text{for all }x>1\]`. -/
def displaysInLine (ts : List PTok) : List PTok := (segs ts).flatMap fun (isFormula, seg) =>
  if !isFormula then seg else
  let rows := displayRows seg
  let line (r : List PTok) : List PTok := (displayAsText r (some true)).getD r
  if rows.length > 1 then rows.flatMap line else line seg

/-- Whether an implication stands behind other statements (`arrowBehind`) in a formula, or in a row of a display. -/
def impliedBeside (seg : List PTok) : Bool :=
  let rows := match displayRows seg with
    | [] => [seg]
    -- (`x>0,&&y>0\implies xy>0`: the signs `&` part two formulas)
    | [r] => if (r.filter isWide).length > (seg.filter isWide).length then [r] else [seg]
    | rows => rows
  rows.any fun r => arrowBehind (wideParts r)

/-- A display whose last formula is one more statement: `\[a>1,\qquad b>2\]` as `\[a>1\quad\text{and}\quad b>2\]`. -/
def lastStatement (seg : List PTok) : Option (List PTok) := do
  let (sides, last) ← displaySides seg
  let q ← sides.getLast?
  let p ← q.head?
  if !last.isNone || sides.length < 2 then none
  -- (the first token of the last formula, by its place)
  let i ← (List.range seg.length).reverse.find? fun i => ((seg.drop i).take q.length).map (·.tok) == q.map (·.tok)
  let mk (t : Tok) : PTok := ⟨t, p.pos, true⟩
  some (seg.take i ++ [mk (.cmd w!"text"), mk .lbrace, mk (.word w!"and"), mk .rbrace, mk (.cmd w!"quad")] ++ seg.drop i)

/-- Whether a display has words beside its formulas. -/
def hasDisplayWords (ts : List PTok) : Bool := (segs ts).any fun s => s.1 && (displaySides s.2).any fun (_, last) => match last with | .words _ => true | _ => false

/-- Whether the words of a display join two statements (`A\quad\text{if }B`, `A\quad\text{and}\quad B`), and not only the parts of a range
(`\text{for all }x\in A\text{ and }y\in B`). -/
def joinsStatements (seg : List PTok) : Bool :=
  let rec go : Bool → List (Bool × List PTok) → Bool
    | _, [] => false
    | range, (words, ts) :: rest =>
      match (if words then ts.findSome? fun p => match p.tok with | .word w => some (Grammar.lower w) | _ => none else none) with
      | none => go range rest
      | some w =>
        [w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"only", w!"exactly", w!"precisely", w!"assuming", w!"once",
          w!"implies"].contains w ||
        (!range && [w!"and", w!"or", w!"but", w!"so", w!"hence", w!"thus", w!"therefore", w!"consequently", w!"while", w!"whereas"].contains w) ||
        go (range || w == w!"for") rest
  match displaySides seg with
  | some (_, .words ps) => go false ps
  | _ => false

/-- The displays whose words join statements, by the places of their first and last tokens. -/
def joinedDisplays (ts : List PTok) : List (Nat × Nat) := (segs ts).filterMap fun s =>
  if !s.1 || !joinsStatements s.2 then none else match s.2.head?, s.2.getLast? with
    | some o, some c => some (o.pos, c.pos)
    | _, _ => none

/-- Whether a display that has a form in the line (`displayAsText`) may group its statements in another way than these words: one with several formulas, with words, or with an arrow between
statements. -/
def mayGroup (seg : List PTok) : Bool := (displayAsText seg).isSome && match displaySides seg with
  | some ([q], .none) => (arrowsAsWords q).isSome
  | _ => true

/-- Whether a display joins a statement to those before it behind a comma, `\[b>2,\text{ and }f(0)=0\]`. -/
def joinsBehindComma (seg : List PTok) : Bool := (displayAsText seg).any fun ts => (ts.zip (ts.drop 1)).any fun (a, b) => a.tok == .punct 44 && match b.tok with
  | .word w => [w!"and", w!"but", w!"or", w!"while", w!"whereas", w!"yet"].contains (Grammar.lower w)
  | _ => false

/-- Whether a formula of a display is made of statements with an arrow between them. -/
def hasArrow (seg : List PTok) : Bool := match displaySides seg with
  | some (sides, _) => sides.any fun q => (arrowsAsWords q).isSome
  | none => false

/-- What a reader sees as one statement: a display of statements that a word or an arrow joins, as one formula, `\[(A\land B)\]` for `\[A\quad\text{and}\quad B\]`, and for `\[A,\qquad B\]` if its
formulas are statements (`several`). None for a display that says something else, or more than that. -/
def displayAsFormula (several : Bool) (seg : List PTok) : Option (List PTok) := do
  let (o, _, labels, c) ← displayBody seg
  let (sides, last) ← displaySides seg
  let mk (t : Tok) : PTok := ⟨t, o.pos, true⟩
  let ends (p : PTok) : Bool := isSpacing p || [Tok.msym 44, .msym 46, .msym 59].contains p.tok
  let bare (q : List PTok) : List PTok := (q.reverse.dropWhile ends).reverse
  let brackets (q : List PTok) : List PTok := mk (.msym 40) :: bare q ++ [mk (.msym 41)]
  let joined (sign : Codes) (qs : List (List PTok)) : List PTok := ((qs.map brackets).intersperse [mk (.cmd sign)]).flatten
  let closing (q : List PTok) : List PTok := (q.reverse.takeWhile ends).reverse
  let shown (inside q : List PTok) : List PTok := o :: labels ++ brackets inside ++ closing q ++ [c]
  match sides, last with
  | [q], .none => if (arrowsAsWords (bare q)).isSome then some (shown q q) else none
  | _ :: _ :: _, .none => if several then some (shown (joined w!"land" sides) (sides.getLast?.getD [])) else none
  | _, .words [(true, ws), (false, q)] =>
    let said := ws.filterMap Grammar.textWord
    if said == [w!"and"] || said == [w!"and", w!"that"] then some (shown (joined w!"land" (sides ++ [q])) q) else match sides with
      | [p] =>
        if said == [w!"or"] || said == [w!"or", w!"that"] then some (shown (joined w!"lor" [p, q]) q)
        else if [[w!"if", w!"and", w!"only", w!"if"], [w!"iff"], [w!"exactly", w!"if"], [w!"exactly", w!"when"], [w!"precisely", w!"if"], [w!"precisely", w!"when"]].contains said then
          some (shown (joined w!"iff" [p, q]) q)
        else if [[w!"implies"], [w!"implies", w!"that"], [w!"only", w!"if"], [w!"only", w!"when"]].contains said then some (shown (joined w!"implies" [p, q]) q)
        else if [[w!"if"], [w!"when"], [w!"whenever"], [w!"provided"], [w!"provided", w!"that"], [w!"assuming"], [w!"assuming", w!"that"], [w!"once"]].contains said then
          some (shown (joined w!"implies" [q, p]) q)
        else none
      | _ => none
  | _, _ => none

/-- The condition at the end of `$D$ for every real number $x$ with $A$ if $C$`: `A`, `C`, the letters that both name, the word (`if` for all that say a condition, `unless`, or `iff`, also for `only if`),
and the sentence without `C`, for a statement `D`. -/
structure LastCondition where
  range : List PTok
  last : List PTok
  shared : List Codes
  link : Codes
  alone : List PTok → List PTok

/-- A condition inside a sentence, `with $A$ or $B$`, `, and suppose that $A$ or $B$`, `If $A$ or $B$, then`: sentences that say what stands in front of it, the condition, and the sentences that
hold it where it stands, in front of the conclusion `d`. -/
structure HeldCondition where
  before : List (List PTok)
  cond : List PTok
  whole : List PTok → List (List PTok)
  /-- It ends the sentence, `$C$ whenever $x$ is a real number with $A$`: what stands behind a comma, `, and $B$ or $D$`, can be a statement of its own. -/
  atEnd : Bool := false
  /-- In `$D$ for every real number $x$ with $A$ if $C$` (`unless`, `if and only if`), where `C` names no letter of the range. -/
  apart : Option LastCondition := none
  /-- Behind it stands `, and $B$`, where `B` names no letter of the range: a statement of its own. -/
  more : Bool := false

/-- What stands before and behind the words `ws` in the tokens of a sentence, each with whether it is one of its words and not one of a formula. -/
def splitAtWords (ws : List Codes) : List (PTok × Bool) → List (PTok × Bool) → Option (List (PTok × Bool) × List (PTok × Bool))
  | _, [] => none
  | acc, t :: rest =>
    let here := ws.zip (t :: rest)
    if here.length == ws.length && here.all fun (w, p, inWords) => inWords && Grammar.textWord p == some w then some (acc.reverse, (t :: rest).drop ws.length)
    else splitAtWords ws (t :: acc) rest

/-- The conditions of the sentence `ts` that a reader may also find in a sentence of their own, `Suppose that $A$ or $B$.` `inForce`: the letters that the sentences before it have introduced. -/
def heldConditions (inForce : List Codes) (ts : List PTok) : List HeldCondition :=
  let fs : List (PTok × Bool) := (segs ts).flatMap fun s => s.2.map fun p => (p, !s.1)
  let isSign (c : Nat) (t : PTok × Bool) : Bool := t.2 && t.1.tok == .punct c
  let body := if fs.getLast?.any (isSign 46) then fs.dropLast else fs
  let at' := (ts.getLast?.map (·.pos)).getD 0
  let toks (xs : List (PTok × Bool)) : List PTok := xs.map (·.1)
  let sent (xs : List PTok) : List PTok := xs ++ [⟨.punct 46, at', false⟩]
  let is (w : Codes) (t : PTok × Bool) : Bool := t.2 && Grammar.textWord t.1 == some w
  let word (w : Codes) : PTok := W at' w
  -- (`Given a real number $x$ with $A$, …` as `For every real number $x$ with $A$, …`)
  let body := if !body.head?.any (is w!"given") then body else if body[1]?.any fun t => is w!"a" t || is w!"an" t then (word w!"for", true) :: (word w!"every", true) :: body.drop 2
    else (word w!"for", true) :: (word w!"all", true) :: body.drop 1
  let conclusion (d : List PTok) : List PTok := sent (word w!"then" :: d)
  let noComma (xs : List (PTok × Bool)) : List (PTok × Bool) := (xs.reverse.dropWhile fun t => isSign 44 t || is w!"and" t).reverse
  -- (`such that`, and `with`, `satisfying`, `that satisfies` or `, where` in front of a formula)
  let such (xs : List (PTok × Bool)) : Option (List (PTok × Bool) × List (PTok × Bool)) :=
    ((splitAtWords [w!"such", w!"that"] [] xs).orElse fun _ => [[w!"with"], [w!"satisfying"], [w!"where"], [w!"that", w!"satisfies"], [w!"that", w!"satisfy"], [w!"which", w!"satisfies"],
      [w!"which", w!"satisfy"]].findSome? fun ws => (splitAtWords ws [] xs).filter fun (_, r) => r.head?.any (!·.2)).map fun (np, s) => (noComma np, s)
  -- (`$x$ and $y$ are real numbers such that $A$ or $B$`)
  let ofLetters (s : List (PTok × Bool)) (whole : List PTok → List (List PTok)) : Option HeldCondition := do
    let (letters, r) ← [w!"is", w!"are"].findSome? fun w => (splitAtWords [w] [] s).filter fun (letters, _) => !letters.isEmpty && letters.all fun t => !t.2 || is w!"and" t || isSign 44 t
    let (np, s) ← such r
    some ⟨[sent (word w!"let" :: toks letters ++ word w!"be" :: toks np)], toks s, whole, false, none, false⟩
  let ofLet : Option HeldCondition := do
    if !body.head?.any (fun t => [w!"let", w!"fix", w!"take", w!"choose", w!"consider"].any (is · t)) then none
    let (np, s) ← such body
    -- (`Let $x\in\mathbb{R}$ be such that $A$`)
    let np := if np.getLast?.any (is w!"be") then np.dropLast else np
    some ⟨[sent (toks np)], toks s, fun d => [ts, conclusion d], false, none, false⟩
  let ofSuppose : Option HeldCondition := do
    let (front, s) ← (splitAtWords [w!"suppose", w!"that"] [] body).orElse fun _ => splitAtWords [w!"assume", w!"that"] [] body
    if front.isEmpty then ofLetters s (fun d => [ts, conclusion d]) else
    some ⟨[sent (toks (noComma front))], toks s, fun d => [ts, conclusion d], false, none, false⟩
  let ofIf : Option HeldCondition := do
    if !body.head?.any (is w!"if") then none
    let (s, _) ← splitAtWords [w!"then"] [] (body.drop 1)
    let whole (d : List PTok) : List (List PTok) := [sent (toks (body.take 1 ++ s) ++ word w!"then" :: d)]
    let s := (s.reverse.dropWhile (isSign 44)).reverse
    some ((ofLetters s whole).getD ⟨[], toks s, whole, false, none, false⟩)
  -- (`… for every real number $x$ with $x>a$ if $a>1$`: a condition of the whole statement, `$x>a$` and `$a>1$`. Not in `for all functions $f$ and $g$ with $f(x)>g(x)$ if $x>1$`, where its
  -- letter is an argument of what stands in front of it)
  let letterOf (t : PTok × Bool) : Option Codes := if t.2 then none else match t.1.tok with
    | .mvar c => some [c]
    | .cmd n => if Grammar.isLetterName n then some (Math.cmdKey n) else none
    | _ => none
  -- (the letters of `xs`, without the one of `\mathbb{R}`)
  let named (xs : List (PTok × Bool)) : List Codes := (xs.foldl (fun (acc : Nat × List Codes) t =>
    if t.1.tok == .cmd w!"mathbb" then (2, acc.2) else if acc.1 != 0 && t.1.tok == .lbrace then (1, acc.2) else (0, if acc.1 != 0 then acc.2 else acc.2 ++ (letterOf t).toList)) (0, [])).2
  -- (the letters that a range introduces: `x` and `y` of `$x,y\in A$`, `f` of `$f\colon A\to B$`; of a chain, `$x<c$`, only the ones that the letters in force and then the letters `older` of
  -- the range in front leave, if there are any)
  let introduced (older : List Codes) (xs : List (PTok × Bool)) : List Codes :=
    let without (vs ls : List Codes) : List Codes := if ls.any (!vs.contains ·) then ls.filter (!vs.contains ·) else ls
    let ofFormula (chain : Bool) (ls : List Codes) : List Codes := if chain then without older (without (inForce.filter (!older.contains ·)) ls) else ls
    let r := xs.foldl (fun (acc : Nat × Bool × Bool × List Codes × List Codes) t =>
      let (depth, behind, chain, now, out) := acc
      let now' := if behind then now else now ++ (letterOf t).toList
      match t.1.tok with
      | .mopen | .mclose => (0, false, false, [], out ++ ofFormula chain now)
      | .msym 40 | .msym 91 | .lbrace => (depth + 1, behind, chain, now, out)
      | .msym 41 | .msym 93 | .rbrace => (depth - 1, behind, chain, now, out)
      | .msym 44 => (depth, behind && depth != 0, chain, now, out)
      | .msym 58 => (depth, true, chain, now, out)
      | .cmd n => (depth, behind || [w!"in", w!"colon", w!"subseteq", w!"subset", w!"subsetneq"].contains n,
          chain || [w!"le", w!"leq", w!"leqslant", w!"ge", w!"geq", w!"geqslant", w!"lt", w!"gt", w!"ne", w!"neq"].contains n, now', out)
      | t => (depth, behind, chain || t == .msym 60 || t == .msym 62, now', out)) (0, false, false, [], [])
    r.2.2.2.2 ++ ofFormula r.2.2.1 r.2.2.2.1
  -- (the letters that a range at the place `j` introduces, `… for all $x<1$`, `… for all $x$ and $y$`)
  let boundAt (older : List Codes) (xs : List (PTok × Bool)) (j : Nat) : List Codes :=
    if !xs[j]?.any (is w!"for") || !xs[j + 1]?.any (fun t => [w!"all", w!"every", w!"each", w!"any", w!"some"].any (is · t)) then [] else
    let r := ((xs.drop (j + 2)).dropWhile (·.2)).takeWhile fun t => !t.2 || is w!"and" t || isSign 44 t
    introduced older (r.takeWhile (!·.2)) ++ (r.zip ((r.drop 1).zip (r.drop 2))).filterMap fun (a, b, c) => if a.1.tok == .mopen && c.1.tok == .mclose then letterOf b else none
  -- (where the letters of the range at the place `j` hold: in the statement directly in front of it, `$B$ and $C$ for all $x<0$`, and in its own conditions, `for all $x$ with $x>1$ and $x<5$`; a range
  -- in front of a statement holds for all that follows)
  let scopeAt (xs : List (PTok × Bool)) (j : Nat) : Nat × Nat :=
    let one (k : Nat) : Bool := xs[k]?.any (·.1.tok == .mopen) && xs[k + 1]?.any (fun t => (letterOf t).isSome) && xs[k + 2]?.any (·.1.tok == .mclose)
    let link (k : Nat) : Bool := xs[k]?.any fun t => is w!"and" t || isSign 44 t
    let start := (((List.range j).reverse.find? fun i => !xs[i + 1]?.any (is w!"only") && xs[i]?.any fun t =>
      isSign 44 t || isSign 59 t || [w!"and", w!"or", w!"but", w!"while", w!"whereas"].any (is · t)).map (· + 1)).getD 0
    let k := j + 2 + ((xs.drop (j + 2)).takeWhile (·.2)).length
    let k := k + ((xs.drop k).takeWhile (!·.2)).length
    let k := (List.range 8).foldl (fun k _ => if link k && one (k + 1) then k + 4 else if link k && link (k + 1) && one (k + 2) then k + 5 else k) k
    (start, if start == j || xs[k]?.any (fun t => [w!"with", w!"such", w!"satisfying", w!"where", w!"that"].any (is · t)) then xs.length else k)
  -- (whether `xs` names one of the letters `own` where no range of its own introduces it)
  let names (own : List Codes) (xs : List (PTok × Bool)) : Bool :=
    let scopes := (List.range xs.length).flatMap fun j => (boundAt own xs j).map fun v => (v, scopeAt xs j)
    own.eraseDups.any fun v => (named xs).contains v &&
      (named ((xs.zipIdx.filter fun (_, i) => !scopes.any fun (w, a, b) => w == v && a ≤ i && i < b).map (·.1))).contains v
  let arguments (xs : List (PTok × Bool)) : List Codes := (xs.foldl (fun (acc : List Bool × Bool × Bool × List Codes) t =>
    let (open', letter, index, out) := acc
    let mine := (letterOf t).toList
    match t.1.tok with
    | .msym 40 => (letter :: open', false, false, out)
    | .lbrace => (index :: open', false, false, out)
    | .msym 41 | .rbrace => (open'.drop 1, !t.2, false, out)
    | .msym 95 => (open', false, true, out)
    | _ => (open', !mine.isEmpty, false, if index || open'.any id then mine ++ out else out)) ([], false, false, [])).2.2.2
  let conditionBehind (own : List Codes) (s : List (PTok × Bool)) : Option (List (PTok × Bool) × Codes × List (PTok × Bool)) := (List.range s.length).findSome? fun i => do
    let (link, n) ← [(w!"iff", [w!"if", w!"and", w!"only", w!"if"]), (w!"iff", [w!"iff"]), (w!"iff", [w!"exactly", w!"if"]), (w!"iff", [w!"exactly", w!"when"]), (w!"iff", [w!"precisely", w!"if"]),
      (w!"iff", [w!"precisely", w!"when"]), (w!"iff", [w!"only", w!"if"]), (w!"iff", [w!"only", w!"when"]), (w!"unless", [w!"unless"]), (w!"if", [w!"if"]), (w!"if", [w!"whenever"]), (w!"if", [w!"when"]),
      (w!"if", [w!"provided", w!"that"]), (w!"if", [w!"provided"]), (w!"if", [w!"assuming", w!"that"]), (w!"if", [w!"assuming"])].findSome? fun (link, ws) =>
        if ((s.drop i).take ws.length).length == ws.length && ((s.drop i).zip ws).all (fun (t, w) => is w t) then some (link, ws.length) else none
    let a := noComma (s.take i)
    let c := s.drop (i + n)
    if a.isEmpty || c.isEmpty || names (own ++ arguments a) c then none
    some (a, link, c)
  let joins (t : PTok × Bool) : Bool := [w!"and", w!"but", w!"while", w!"whereas"].any (is · t)
  -- (no word of a further condition stands in front of the place `i`: not in `… with $x>2$ if and only if $x^3>8$, or $f(x)>1$ for all $x\in A$`)
  let plain (s : List (PTok × Bool)) (i : Nat) : Bool := !(s.take i).any fun t =>
    [w!"if", w!"iff", w!"only", w!"when", w!"whenever", w!"unless", w!"provided", w!"assuming", w!"exactly", w!"precisely"].any (is · t)
  -- (the word in front of a statement with a range of its own for a letter `own`)
  let again (own : List Codes) (s : List (PTok × Bool)) : Option Nat := do
    let j ← (List.range s.length).find? fun j => (boundAt own s j).any own.contains
    (List.range j).reverse.find? fun i => i != 0 && !s[i + 1]?.any (is w!"only") && s[i]?.any fun t => is w!"or" t || isSign 44 t || joins t
  -- (`… for all integers $n$ with $n\ge1$, and if $a_2=0$, then $a_1=1$`: behind the comma a statement that names no letter of the range, and is no condition of it. Also
  -- `$f(x)=0$ for all $x$ with $\abs{x}\ge2$ and $f(x)>0$ for all $x\in(-2,2)$`, with a range of its own for this letter, and `$f(x)=0$ for all $x$ with $x>2$, $f(y)>0$ for all $y$ with $y<2$,
  -- and $f(2)=0$`: the first such place. In `… with $x>2$ if $f(0)=0$ and $f(x)>1$ for all $x<0$` the word `and` goes on with the condition behind `if`)
  let ownStatement (own : List Codes) (s : List (PTok × Bool)) : Option (List (PTok × Bool)) :=
    let comma (i : Nat) : Bool := i != 0 && s[i]?.any (isSign 44) && !names own (s.drop i)
    let behindComma := (List.range s.length).find? fun i => comma i && s[i + 1]?.any joins
    let listed := (List.range s.length).find? fun i => comma i &&
      (let r := (s.drop (i + 1)).takeWhile fun t => !(isSign 44 t || is w!"or" t || joins t)
       (List.range r.length).any fun j => j != 0 && r[j]?.any (is w!"for") && r[j + 1]?.any fun t => [w!"all", w!"every", w!"each", w!"any", w!"some"].any (is · t))
    let anew := (again own s).filter fun i => !s[i]?.any (is w!"or") && (plain s i || s[i]?.any (isSign 44) || s[i - 1]?.any (isSign 44))
    ((([behindComma, listed, anew].filterMap id).foldl (fun (m : Option Nat) i => some (m.elim i (min i))) none).map fun i => noComma (s.take i)).filter (!·.isEmpty)
  -- (`… for all real numbers $x$ and $y$ with $A$ or $B$`, and in front of the statement; `Given real numbers $x$ and $y$ with $A$ or $B$, we have …`)
  let ofRange : Codes × List (PTok × Bool) × List (PTok × Bool) → List HeldCondition := fun (q, front, r) => Option.toList (α := List HeldCondition) (do
    -- (`$B$, that is, for every real number $x$ with $A$ we have …`: the range stands in front of its statement)
    let (front, body) := if front.getLast?.any fun t => isSign 44 t || isSign 59 t || [w!"that", w!"then", w!"and", w!"but", w!"so", w!"hence", w!"thus", w!"therefore", w!"while"].any (is · t)
      then ([], body.drop front.length) else (front, body)
    -- (`For all real numbers $x$ and $y$, if $A$ or $B$, then …`)
    let inner : Option (List (PTok × Bool) × List (PTok × Bool)) := do
      if !front.isEmpty then none
      let (np, s) ← splitAtWords [w!"if"] [] r
      if !np.getLast?.any (isSign 44) then none
      let (s, _) ← splitAtWords [w!"then"] [] s
      some (noComma np, (s.reverse.dropWhile (isSign 44)).reverse)
    let (np, s) ← inner.orElse fun _ => such r
    let noun := np.takeWhile (·.2)
    let letters := (np.dropWhile (·.2)).takeWhile fun t => !t.2 || is w!"and" t || isSign 44 t
    -- (`for every element $x$ of $A$ such that …`: `Let $x$ be an element of $A$.`)
    let more := np.drop (noun.length + letters.length)
    if letters.isEmpty then none
    -- (`for every $x$ such that …`, `for all $n$ with …`: `Let $x$ be a real number.`, `Let $n$ be an integer.`; `for every $x>1$ such that …`: `Let $x>1$.`)
    let bare : Bool := noun.isEmpty && letters.all fun t => t.2 || [.mopen, .mclose, .msym 44].contains t.1.tok || (letterOf t).isSome
    let nouns : List Codes := if !bare then [] else (if (letters.filterMap letterOf).all Math.indexLetters.contains then [w!"integers"] else [w!"real", w!"numbers"])
    let noun := noun ++ nouns.map fun w => (word (if q != w!"all" && w == w!"integers" then w!"integer" else if q != w!"all" && w == w!"numbers" then w!"number" else w), true)
    let vowel : Bool := (noun.head?.bind fun t => Grammar.textWord t.1).any fun w => w.head?.any [97, 101, 105, 111, 117].contains
    -- (`for all real numbers $x$ with …`, with one letter: `Let $x$ be a real number.`)
    let one : Bool := q == w!"all" && !letters.any fun t => t.2 || t.1.tok == .msym 44
    let noun := if !one then noun else noun.dropLast ++ (noun.getLast?.toList.map fun t => ({ t.1 with tok := match t.1.tok with | .word w => .word ((Grammar.DefForm.singular w).getD w) | k => k }, t.2))
    let article : List PTok := if q == w!"all" && !one then [] else [word (if vowel then w!"an" else w!"a")]
    let first := if noun.isEmpty then sent (word w!"let" :: toks (letters ++ more)) else sent (word w!"let" :: toks letters ++ word w!"be" :: article ++ toks (noun ++ more))
    if inner.isSome then
      let upTo := body.take (body.length - r.length + np.length + 2 + s.length)
      some [⟨[first], toks s, fun d => [sent (toks upTo ++ ⟨.punct 44, at', false⟩ :: word w!"then" :: d)], false, none, false⟩]
    else if front.isEmpty then do
      -- (behind the condition a comma, or none: `such that $A$ or $B$ we have …`, `, it holds that …`, and the one comma of `such that $A$ or $B$, $C$`; the words can also be a part of the
      -- condition, `with $A$ if $B$ and for every $y>0$ we have $C$, we have …`)
      let ends : List (List (PTok × Bool)) := (List.range s.length).filterMap fun i =>
        if [[w!"we", w!"have"], [w!"it", w!"holds"], [w!"one", w!"has"]].any fun ws => ((s.drop i).take 2).length == 2 && ((s.drop i).zip ws).all fun (t, w) => is w t then some (s.take i) else none
      let ends := if !ends.isEmpty then (ends.take 1 ++ (ends.drop 1).filter fun e => e.getLast?.any (isSign 44)).take 2 else
        if (s.filter (isSign 44)).length == 1 then [s.takeWhile (!isSign 44 ·) ++ (s.filter (isSign 44))] else []
      let upTo := body.take (body.length - r.length + np.length)
      let link := (r.drop np.length).take (r.length - np.length - (such r |>.map (·.2.length)).getD 0)
      some (ends.map fun s => ⟨[first], toks (s.reverse.dropWhile (isSign 44)).reverse, fun d => [sent (toks (upTo ++ link ++ s) ++ word w!"we" :: word w!"have" :: d)], false, none, false⟩)
    else
      let range := (body.drop front.length).take (body.length - front.length - s.length)
      let own := introduced [] letters
      -- (`If $A$ for all $x$ with $B$, then $C$`, `either $A$ for all $x$ with $B$ or $C$`, and `$A$ for all $x$ with $B$, or $C$` where `C` does not name `x`: the condition ends in front of `C`)
      let either' : Bool := front.foldl (fun (o : Bool) t => if is w!"either" t then true else o && !is w!"or" t) false
      let ends : Option Nat := ((if front.any (is w!"if") then s.findIdx? (is w!"then") else none).orElse fun _ =>
        if either' && (s.filter (is w!"or")).length == 1 then s.findIdx? (is w!"or") else none).orElse fun _ =>
          ((s.findIdx? (isSign 44)).filter fun i => plain s i && s[i + 1]?.any (is w!"or") && !names own (s.drop (i + 2))).orElse fun _ =>
            (again own s).filter fun i => plain s i && s[i]?.any (is w!"or")
      let s := match ends with | some i => noComma (s.take i) | none => s
      let cond := (ownStatement own s).getD s
      some [{ before := [first], cond := toks cond, whole := fun d => [sent (word w!"then" :: d ++ toks (range ++ s))], more := cond.length < s.length,
              apart := (conditionBehind own cond).map fun (a, link, c) =>
                { range := toks a, last := toks c, shared := (named c).filter (fun v => (named a).contains v && names [v] c), link, alone := fun d => sent (word w!"then" :: d ++ toks (range ++ a)) } }]) |>.flatten
  let ranges : List (Codes × List (PTok × Bool) × List (PTok × Bool)) :=
    body.zipIdx.filterMap fun (t, i) => if !is w!"for" t then none else
      ([w!"all", w!"every", w!"each", w!"any"].find? fun w => body[i + 1]?.any (is w)).map fun q => (q, body.take i, body.drop (i + 2))
  -- (`$C$ whenever $x$ is a real number with $A$ or $B$`)
  let ofEnd : Option HeldCondition := do
    let (front, r) ← [[w!"whenever"], [w!"if"], [w!"when"], [w!"provided", w!"that"], [w!"assuming", w!"that"]].findSome? fun ws => splitAtWords ws [] body
    if front.isEmpty then none
    (ofLetters r fun d => [sent (word w!"then" :: d ++ toks (body.drop front.length))]).map fun k => { k with atEnd := true }
  [ofLet, ofSuppose, ofIf].filterMap id ++ (ranges.take 4).flatMap ofRange ++ ofEnd.toList

/-- A sentence that begins with a display and goes on behind a comma with one more statement, `Then \[A\], and $B$ for all $x<1$.`, as two sentences. -/
def displayInFront (ts : List PTok) : Option (List PTok × List PTok) := match segs ts with
  | (false, front) :: (true, d) :: (false, c :: j :: words') :: more => do
    if d.head?.any (·.tok == .mopen) then none
    let rest := words' ++ unsegs more
    let words := front.filterMap Grammar.textWord
    let assumed : Bool := words == [w!"suppose", w!"that"] || words == [w!"assume", w!"that"]
    if words.length != front.length || !(assumed || [[], [w!"then"], [w!"we", w!"have"], [w!"then", w!"we", w!"have"]].contains words) then none
    if c.tok != .punct 44 || !(Grammar.textWord j).any [w!"and", w!"but", w!"while", w!"whereas"].contains then none
    let rest := if (rest.head?.bind Grammar.textWord) == some w!"that" then rest.drop 1 else rest
    some (front ++ d ++ [⟨.punct 46, c.pos, false⟩], if assumed then front ++ rest else rest)
  | _ => none

/-- A statement of a sentence (`divided`). -/
structure DividedPart where
  /-- The sentences that the statement can be, the likeliest one first. -/
  ways : List (List PTok)
  /-- The sentences that the part up to the end of the statement can be, and those of each longer part that begins with the statement. -/
  front : List (List PTok) := []
  longer : List (List (List PTok)) := []
  /-- Whether the statement has a word for something in front of it, `it`, `these`. -/
  refers : Bool := false

/-- The statements of the sentence `ts` that a comma or a semicolon divides, `$A$, and $B$`, `$A$, but $B$; $C$`, whether the statements one after the other say what the sentence says, and whether
an `or` joins some of them. A statement comes in the ways in which it can be a sentence: with the words in front of the first one (`Suppose that`, `If $C$, then`, `Every $x>0$ satisfies`) and
without them, and with what stands at the end about all of them (`, for all integers $n$`, `, where $a>0$`). There is no place to divide in a list (`$A$, $B$, and $C$`) and in a condition in front
(`If $A$, and $B$, then $C$`), and none in front of `and that $B$` and `and such that $B$`. -/
def divided (ts : List PTok) : Option (List DividedPart × Bool × Bool) := do
  let fs : List (PTok × Bool) := (segs ts).flatMap fun s => s.2.map fun p => (p, !s.1)
  let fs := if fs.getLast?.any fun t => t.2 && t.1.tok == .punct 46 then fs.dropLast else fs
  let last ← fs.getLast?
  let word (t : Option (PTok × Bool)) : Option Codes := t.bind fun t => if t.2 then Grammar.textWord t.1 else none
  let isWord (ws : List Codes) (t : Option (PTok × Bool)) : Bool := (word t).any ws.contains
  let sign (c : Nat) (t : Option (PTok × Bool)) : Bool := t.any fun t => t.2 && t.1.tok == .punct c
  let joins : List Codes := [w!"and", w!"but", w!"while", w!"whereas", w!"so", w!"hence", w!"thus", w!"therefore", w!"yet", w!"or"]
  let conditions : List Codes := [w!"if", w!"for", w!"given", w!"when", w!"whenever", w!"since", w!"as", w!"because", w!"while", w!"although", w!"unless", w!"assuming", w!"provided", w!"once",
    w!"under", w!"with"]
  -- (the words in front of the first statement: `Suppose that`, `If $C$, then`, `For all $x$ we have`, `Every $x>0$ satisfies`)
  let start := (fs.findIdx? fun t => !isWord [w!"then", w!"hence", w!"thus", w!"so", w!"therefore", w!"moreover", w!"furthermore", w!"also", w!"finally", w!"consequently", w!"now"] (some t) &&
    !sign 44 (some t)).getD 0
  let assumed : Bool := isWord [w!"suppose", w!"assume"] fs[start]?
  -- (`$f$ is bounded, that is, for all $x>0$ we have $A$, and $B$`: the words in front of the statement are those behind `that is`)
  let restated : Option Nat := if assumed || isWord (conditions ++ [w!"every", w!"each", w!"any", w!"all", w!"let"]) fs[start]? then none else
    (List.range fs.length).find? fun i => i ≥ start + 3 && isWord [w!"that"] fs[i - 3]? && isWord [w!"is"] fs[i - 2]? && sign 44 fs[i - 1]?
  -- (what stands behind the last statement and is said of all)
  let ofAll : List Codes := [w!"where", w!"for", w!"if", w!"when", w!"whenever", w!"unless", w!"provided", w!"assuming", w!"given", w!"with"]
  -- (a comma of a list stands in front of the place `i`: no `and` or `or` behind it. The comma in front of a reason or of `that is` is none, `$A$, since $B$; $C$`, and none is that behind words
  -- without a formula, `Moreover, $A$, and $B$`, `$A$, that is, $B$, and $C$`)
  let noItem : List Codes := [w!"we", w!"then", w!"that", w!"which", w!"since", w!"because", w!"as", w!"although", w!"though", w!"by", w!"in", w!"i", w!"e", w!"namely"]
  let said (lead k : Nat) : Bool := (((fs.take k).drop lead).reverse.takeWhile fun t => !sign 44 (some t)).any (!·.2)
  let inList (lead i : Nat) : Bool := (List.range i).any fun k => k ≥ lead && sign 44 fs[k]? && said lead k && !isWord (joins ++ ofAll ++ noItem) fs[k + 1]? &&
    !(List.range i).any fun n => n > k && isWord [w!"and", w!"or"] fs[n]?
  let start := (restated.filter fun i => isWord conditions fs[i]? &&
    !(List.range i).any fun j => (sign 44 fs[j]? && isWord joins fs[j + 1]? && !inList start j) || sign 59 fs[j]?).getD start
  let behind (is : Nat → Bool) : Option Nat := (List.range fs.length).find? fun i => i > start && is i
  let verb : Option Nat := if isWord [w!"every", w!"each", w!"any", w!"all"] fs[start]? then behind fun i => isWord [w!"satisfies", w!"satisfy"] fs[i]? else none
  let given : Bool := isWord conditions fs[start]? || verb.isSome
  let lead : Nat ← if assumed then some (start + if isWord [w!"that"] fs[start + 1]? then 2 else 1) else if verb.isSome then verb.map (· + 1) else if !given then some 0 else
    (behind fun i => isWord [w!"then"] fs[i]? || (isWord [w!"we"] fs[i]? && isWord [w!"have"] fs[i + 1]?)).map fun i => if isWord [w!"then"] fs[i]? then i + 1 else i + 2
  -- (`, with equality if and only if $x=y$`, `, where equality holds if $x=y$` belong to the last statement)
  let ofLast (i : Nat) : Bool := isWord [w!"with", w!"where"] fs[i + 1]? && [fs[i + 2]?, if isWord [w!"strict"] fs[i + 2]? then fs[i + 3]? else none].any (isWord [w!"equality", w!"inequality"])
  let tail := ((List.range fs.length).reverse.find? fun i => i > lead && ((sign 44 fs[i]? && isWord (ofAll ++ joins) fs[i + 1]?) || sign 59 fs[i]?)).filter fun i =>
    sign 44 fs[i]? && isWord ofAll fs[i + 1]? && !ofLast i
  -- (`$x+c>x$, where $c$ is a positive real number, and $c<1$`: such a clause goes on up to the end with a bound on its letters; a statement behind `where $S=x+1$` is one of its own)
  let isLetter (t : PTok × Bool) : Bool := !t.2 && match t.1.tok with | .mvar _ => true | .cmd n => Grammar.isLetterName n | _ => false
  let clause := behind fun i => i > lead && sign 44 fs[i]? && isWord [w!"where"] fs[i + 1]? && !ofLast i &&
    let inside := fs.drop (i + 2)
    let named := inside.takeWhile fun t => !isWord [w!"is", w!"are"] (some t)
    let bound := (inside.reverse.takeWhile (!·.2)).reverse
    let words := inside.take (inside.length - bound.length)
    let own (t : PTok × Bool) : Bool := named.any fun n => isLetter n && n.1.tok == t.1.tok
    named.length < words.length && isWord [w!"and", w!"but"] words.getLast? && sign 44 words.dropLast.getLast? &&
      ((bound.filter isLetter).all own || (bound.any (·.1.tok == .cmd w!"in") && (bound.find? isLetter).any own))
  let tail := (clause.orElse fun _ => tail).getD fs.length
  let suchThat (k : Nat) : Bool := isWord [w!"such"] fs[k]? && isWord [w!"that"] fs[k + 1]?
  let places := (List.range tail).filter fun i => i > lead && ((sign 44 fs[i]? && isWord joins fs[i + 1]?) || sign 59 fs[i]?) && !isWord [w!"that"] fs[i + 2]? &&
    !suchThat (i + 2) && !suchThat (i + 3) && !inList lead i
  if places.isEmpty then none
  -- (the words of the sentence behind the place `a`, or from the beginning, up to the place `j`)
  let between (a : Option Nat) (j : Nat) : List (PTok × Bool) := match a with
    | none => fs.take j
    | some i =>
      let xs := (fs.take j).drop (i + 1)
      if isWord [w!"and", w!"but", w!"while", w!"whereas", w!"yet", w!"or"] xs.head? then xs.drop 1 else xs
  let ways (a : Option Nat) (j : Nat) : List (List PTok) :=
    let xs := between a j
    -- (`Suppose that $n$ is odd, so $n^2$ is odd`: the consequence is a claim, and no assumption)
    let claimed : Bool := assumed && (isWord [w!"so", w!"hence", w!"thus", w!"therefore", w!"consequently", w!"then"] xs.head? || (isWord [w!"in"] xs.head? && isWord [w!"particular"] xs[1]?))
    let xss := if a.isSome && lead != 0 && !claimed then [fs.take lead ++ xs, xs] else [xs]
    (xss.flatMap fun x => if tail < fs.length then [x ++ fs.drop tail, x] else [x]).map fun x => x.map (·.1) ++ [⟨.punct 46, last.1.pos, false⟩]
  let refers (xs : List (PTok × Bool)) : Bool := xs.any fun t => isWord [w!"it", w!"its", w!"they", w!"them", w!"their", w!"this", w!"these", w!"those", w!"former", w!"latter", w!"respectively",
    w!"same", w!"other", w!"conversely", w!"similarly", w!"otherwise"] (some t)
  let ends := places ++ [tail]
  let few : Bool := places.length ≤ 4
  let parts : List DividedPart := ((none :: places.map some).zip ends).zipIdx.map fun ((a, j), k) =>
    { ways := ways a j, refers := a.isSome && refers (between a j), front := if few && k != 0 && j != tail then ways none j else [],
      longer := if few && k != 0 then (ends.drop (k + 1)).filterMap fun j => if refers (between a j) then none else some (ways a j) else [] }
  -- (`$A$ if and only if $B$, or equivalently, $C$` goes on with the equivalence)
  let linked (i : Nat) : Bool := (List.range i).any fun k => isWord [w!"iff", w!"equivalent"] fs[k]? || (fs[k]?).any (fun t => (arrowWords t.1.tok).isSome) ||
    (isWord [w!"if", w!"when"] fs[k + 1]? && isWord [w!"only", w!"exactly", w!"precisely", w!"just"] fs[k]?)
  let either : Bool := places.any fun i => isWord [w!"or"] fs[i + 1]? && (!isWord [w!"equivalently"] fs[i + 2]? || linked i)
  let whole : Bool := !given && !isWord [w!"let", w!"fix", w!"take", w!"choose", w!"consider", w!"define", w!"denote", w!"put", w!"set", w!"write"] fs[start]? && tail == fs.length && !either &&
    !parts.any (·.refers)
  some (parts, whole, either)

/-- `If $a<2$, then $A$ or $B$` for `$A$ or $B$ if $a<2$`: the sentence `ts` with the condition at its end in front, where its statement has the word `or`. -/
def conditionMovedUp (ts : List PTok) : Option (List PTok) := do
  let fs : List (PTok × Bool) := (segs ts).flatMap fun s => s.2.map fun p => (p, !s.1)
  let fs := if fs.getLast?.any fun t => t.2 && t.1.tok == .punct 46 then fs.dropLast else fs
  let word (i : Nat) : Option Codes := fs[i]?.bind fun t => if t.2 then Grammar.textWord t.1 else none
  let (i, n) ← (List.range fs.length).reverse.findSome? fun i => [[w!"provided", w!"that"], [w!"assuming", w!"that"], [w!"if"], [w!"whenever"], [w!"when"], [w!"provided"], [w!"assuming"]].findSome? fun ws =>
    if i != 0 && (ws.zipIdx.all fun (w, k) => word (i + k) == some w) then some (i, ws.length) else none
  if (word (i - 1)).any [w!"only", w!"exactly", w!"precisely", w!"and", w!"or", w!"that", w!"called", w!"even"].contains then none
  let start := (fs.findIdx? fun t => !(t.2 && (Grammar.textWord t.1).any [w!"then", w!"hence", w!"thus", w!"so", w!"therefore", w!"moreover", w!"also"].contains)).getD 0
  let start := start + if word start == some w!"suppose" || word start == some w!"assume" then (if word (start + 1) == some w!"that" then 2 else 1) else 0
  let said := (fs.take i).drop start
  let said := if said.getLast?.any fun t => t.2 && t.1.tok == .punct 44 then said.dropLast else said
  let cond := fs.drop (i + n)
  let p := (fs[i]?.map (·.1.pos)).getD 0
  let has (ws : List Codes) (xs : List (PTok × Bool)) : Bool := xs.any fun t => t.2 && (Grammar.textWord t.1).any ws.contains
  if cond.isEmpty || !has [w!"or"] said || has [w!"if", w!"then", w!"let", w!"called", w!"say", w!"either"] said || has [w!"then", w!"where"] cond ||
      (said ++ cond).any (fun t => t.2 && (t.1.tok == .punct 44 || t.1.tok == .punct 59)) then none
  some ((fs.take start).map (·.1) ++ W p w!"if" :: cond.map (·.1) ++ ⟨.punct 44, p, false⟩ :: W p w!"then" :: said.map (·.1) ++ [⟨.punct 46, p, false⟩])

/-- Whether an assumption says `every $x>1$ satisfies $A$ implies $B$`: `implies` can go on with what every such `x` satisfies, or join two statements. -/
def satisfiesImplies (ts : List PTok) : Bool :=
  let ws : List (Option Codes) := ts.map fun p => match p.tok with | .word w => some (Grammar.lower w) | .punct _ => some [] | _ => none
  (List.range ws.length).any fun i => (ws[i]?.join).any [w!"satisfies", w!"satisfy"].contains &&
    (ws.take i).any (·.any [w!"suppose", w!"assume", w!"let", w!"such"].contains) &&
    ((ws.drop (i + 1)).filterMap id).head?.any [w!"implies", w!"imply"].contains

/-- Whether the statements of a condition are joined in more than one way, `$A$ or $B$ and $C$`, `$A$ if $B$, and $C$`, `$A$ for all $n\le5$ and $C$`, so that a reader has to group them; in a noun
phrase (`inPhrase`), `real numbers $x$ and $y$ such that $x>0$ whenever $y>0$`, also whether one of them stands under a condition. -/
def mixesLinks (inPhrase : Bool) (cond : List PTok) : Bool :=
  let conditions : List Codes := [w!"if", w!"unless", w!"when", w!"whenever", w!"provided", w!"assuming", w!"once", w!"long"]
  -- (also the words of a display)
  let word (p : PTok) : Option Codes := match p.tok with | .word w => some (Grammar.lower w) | _ => none
  let links (p : PTok) (next : Option PTok) : Nat × Nat × Nat := match word p with
    | some w =>
      if conditions.contains w || (w == w!"for" && next.any fun q => q.tok == .mopen || q.tok == .rbrace) then (1, 1, 1)
      else if [w!"implies", w!"imply"].contains w then (1, 1, 1)
      else if [w!"or", w!"iff"].contains w then (0, 1, 1)
      -- (a range or an object in the condition: does it hold for what stands behind it?)
      else if w == w!"there" || (w == w!"for" && (next.bind word).any [w!"all", w!"every", w!"each", w!"any", w!"some"].contains) then (0, 1, 1)
      else if [w!"and", w!"but", w!"while", w!"whereas", w!"hence", w!"so", w!"thus", w!"therefore"].contains w || (w == w!"that" && (next.bind word) == some w!"is") then (0, 0, 1) else (0, 0, 0)
    | none => if p.tok == .punct 44 && next.any fun q => q.tok == .mopen then (0, 0, 1) else (0, 0, 0)
  let rec go : Nat → List PTok → Nat × Nat × Nat
    | 0, _ | _, [] => (0, 0, 0)
    | f + 1, p :: rest =>
      -- (`if and only if` is one link)
      let equiv : Bool := word p == some w!"if" && (rest.take 3).filterMap word == [w!"and", w!"only", w!"if"]
      let (a, b, c) := if equiv then (0, 1, 1) else links p rest.head?
      let (a', b', c') := go f (if equiv then rest.drop 3 else rest)
      (a + a', b + b', c + c')
  let (under, strong, all) := go (cond.length + 1) cond
  (strong ≥ 1 && all ≥ 2) || (inPhrase && under ≥ 1)

/-- The sentence with `and` for each `and that` behind the words of a condition, `provided that $A$ and that $B$`, `such that $A$, and that $B$ if $C$`. `none` where there is no such place: behind
`Suppose that $A$` or `it follows that $A$`, `and that` goes on with these words. -/
def plainAnd (ts : List PTok) : Option (List PTok) :=
  -- (`If there is no $k$ with $A$ and that $B$, then $C$`: in front of `then` and `we have` no statement of its own begins)
  let closed (r : List PTok) : Bool := (r.zip (r.drop 1 ++ r.take 1)).any fun (a, b) => Grammar.textWord a == some w!"then" || (Grammar.textWord a == some w!"we" && Grammar.textWord b == some w!"have")
  -- (`outer`: whether such words stand in front; `cond`: whether the last words begin a condition; the word before)
  let rec go : Bool → Bool → Codes → List PTok → List PTok
    | _, _, _, [] => []
    | outer, cond, before, t :: r =>
      let w := (Grammar.textWord t).getD []
      if w == w!"that" then
        if before == w!"and" then (if cond && !outer && !closed r then go outer cond w r else t :: go outer cond w r)
        else if [w!"such", w!"provided", w!"assuming", w!"so"].contains before then t :: go outer true w r
        else t :: go true cond w r
      else if [w!"if", w!"when", w!"whenever", w!"unless", w!"iff"].contains w then t :: go outer true w r
      else if w == w!"then" then t :: go outer false w r
      else t :: go outer cond w r
  let ts' := go false false [] ts
  if ts'.length == ts.length then none else some ts'

/-- The sentence with `if` for `whenever` or `when`, where no other word begins a condition and the letters of the first formula behind it are all `known`: `whenever $x>0$` with a new `x` is a range. -/
def withIf (known : List Codes) (ts : List PTok) : Option (List PTok) := do
  let conditions : List Codes := [w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"assuming", w!"once", w!"suppose", w!"exactly", w!"precisely"]
  let is (ws : List Codes) (t : PTok) : Bool := (Grammar.textWord t).any ws.contains
  let [i] := (List.range ts.length).filter fun i => ts[i]?.any (is conditions) | none
  let t ← ts[i]?
  if !is [w!"whenever", w!"when"] t then none
  let φ := ((ts.drop (i + 1)).dropWhile (!·.math)).takeWhile (·.math)
  let letters := (φ.zip (φ.drop 1)).filterMap fun (p, q) => match p.tok with
    | .mvar c => if q.tok == .msym 95 then none else some [c]
    | .cmd n => if Grammar.isLetterName n then some (Math.cmdKey n) else none
    | _ => none
  if letters.isEmpty || !letters.all known.contains then none
  some (ts.take i ++ W t.pos w!"if" :: ts.drop (i + 1))

/-- A conclusion about the letters of a condition that says nothing, `$x=x\land y=y$`, with the letters of `known` alone if it names one. `members`: about a member `$a_1=a_1$` of a sequence of `known`. -/
def neutralClaim (known : List Codes) (cond : List PTok) (members : Bool := false) : List PTok :=
  let ms := (segs cond).flatMap fun s => if s.1 then s.2 else []
  let letters := ((ms.zip (ms.drop 1)).filterMap fun (p, q) =>
    let isLetter : Bool := match p.tok with | .mvar _ => true | .cmd n => Grammar.isLetterName n | _ => false
    if isLetter && q.tok != .msym 95 then some p.tok else none).eraseDups
  let held := letters.filter fun t => known.contains (symKey ⟨t, 0, true⟩)
  let letters := (if held.isEmpty then letters else held).take 6
  let at' := (cond.head?.map (·.pos)).getD 0
  let mk (t : Tok) : PTok := ⟨t, at', true⟩
  let first : Option Tok := if !members then none else (ms.zip (ms.drop 1)).findSome? fun (p, q) => if q.tok == .msym 95 && known.contains (symKey p) then some p.tok else none
  if let some t := first then [mk .mopen, mk t, mk (.msym 95), mk (.mnum 1), mk (.msym 61), mk t, mk (.msym 95), mk (.mnum 1), mk .mclose] else
  if members || letters.isEmpty then [] else mk .mopen :: ((letters.map fun t => [mk t, mk (.msym 61), mk t]).intersperse [mk (.cmd w!"land")]).flatten ++ [mk .mclose]

/-- The parts of a formula of the line that a comma and a wide space divide as formulas of their own, where the last one says over what a letter ranges: `$u(x)\le x$, $x\in A$` for
`$u(x)\le x,\quad x\in A$`. -/
def wideApart (ts : List PTok) : List PTok := (segs ts).flatMap fun s =>
  match s.2.head?, s.2.getLast? with
  | some o, some c =>
    if !s.1 || o.tok != .mopen || !s.2.any isWide then s.2 else
    let ps := ((partsTop isWide 0 [] (inner s.2)).map trimSpaces).filter (!·.isEmpty)
    if ps.length < 2 || !ps.dropLast.all (fun p => p.getLast?.any (·.tok == .msym 44)) || !ps.getLast?.any (fun p => !(rangeOf p).1.isEmpty) then s.2 else
    ps.zipIdx.flatMap fun (p, i) =>
      let pos := (p.head?.map (·.pos)).getD o.pos
      if i + 1 == ps.length then ⟨.mopen, pos, true⟩ :: p ++ [c] else (if i == 0 then o else ⟨.mopen, pos, true⟩) :: p.dropLast ++ [⟨.mclose, ((p.getLast?.map (·.pos)).getD pos), true⟩, comma ((p.getLast?.map (·.pos)).getD pos)]
  | _, _ => s.2

/-- Whether a display only sets statements beside each other, with nothing or `and` between them: `\[A,\qquad B\]`, `\[A\quad\text{and}\quad B\]`. -/
def sideBySide (seg : List PTok) : Bool := (displayAsText seg).any fun ts => ts.all fun p => p.math || match p.tok with
  | .mopen | .mclose | .punct 44 => true
  | .word w => [w!"and", w!"that"].contains (Grammar.lower w)
  | _ => false

/-- These displays as pieces of the line, `$A$ if $B$`. -/
def joinedInline (ts : List PTok) : List PTok :=
  (segs ts).flatMap fun s => if s.1 && joinsStatements s.2 then (displayAsText s.2).getD s.2 else s.2

/-- The displays of a sentence as pieces of its line (`displayAsText`): `with \[x>1\]` is `with $x>1$`. -/
def displaysInline (ts : List PTok) : List PTok :=
  (segs ts).flatMap fun s => if s.1 then (displayAsText s.2).getD s.2 else s.2

/-- The words and the formulas of a display one after another, whatever its rows and spaces are, and `\forall` as words: to look for a wording in it, and not to read it. -/
def displayPieces (seg : List PTok) : List PTok :=
  let close (cur out : List PTok) : List PTok :=
    let cur := (cur.reverse.dropWhile fun t => [Tok.msym 44, .msym 46, .msym 59, .msym 58].contains t.tok).reverse
    match cur.head?, cur.getLast? with
    | some a, some b => out ++ ⟨.mopen, a.pos, true⟩ :: cur ++ [⟨.mclose, b.pos, true⟩]
    | _, _ => out
  -- (the first number: 1 behind `\text`, 2 inside its braces)
  let body := seg.filter fun t => match t.tok with | .begin _ | .finish _ => false | _ => true
  let r := body.foldl (fun (acc : Nat × List PTok × List PTok) t =>
    let (box, cur, out) := acc
    if box == 2 then (if t.tok == .rbrace then (0, [], out) else (2, [], out ++ [match t.tok with | .word _ => { t with math := false } | _ => t]))
    else if box == 1 && t.tok == .lbrace then (2, [], out)
    else if isWide t || t.tok == .msym 38 || t.tok == .csym 92 then (0, [], close cur out)
    else match t.tok with
      | .word _ => (0, [], close cur out ++ [{ t with math := false }])
      | .cmd n => if n == w!"text" then (1, [], close cur out) else if n == w!"forall" then (0, [], close cur out ++ [W t.pos w!"for", W t.pos w!"all"]) else (0, cur ++ [t], out)
      | _ => (0, cur ++ [t], out)) (0, [], [])
  close r.2.1 r.2.2

/-- Whether a piece of a sentence is a display. -/
def isDisplay (s : Bool × List PTok) : Bool := s.1 && s.2.head?.any fun o => match o.tok with | .begin _ => true | _ => false

/-- The displays of one formula that go on with a range, `$a+b>2$ for all $a>1$ and \[b>1\]`, as formulas of the line: nothing but the place of the formula is
different in print, and the sentence is read, or refused, as in the line. The label of such a display names no statement. -/
def rangeDisplaysInline (ts : List PTok) : List PTok :=
  let ss := segs ts
  let shown (seg : List PTok) : Bool := seg.head?.any fun o => match o.tok with | .begin _ => true | _ => false
  if !ss.any (fun s => s.1 && shown s.2) then ts else
  let wordsOf (seg : List PTok) : List Codes := seg.map fun p => match p.tok with | .word w => Grammar.lower w | _ => []
  -- (`for all`, `for every real number`)
  let ranged (seg : List PTok) : Bool :=
    let np := (wordsOf seg).reverse.takeWhile fun w => !w.isEmpty && w != w!"for"
    (wordsOf seg).reverse[np.length]? == some w!"for" &&
      !np.any [w!"which", w!"we", w!"have", w!"has", w!"holds", w!"is", w!"are", w!"that", w!"with", w!"then", w!"let", w!"and", w!"or"].contains
  let joins (seg : List PTok) : Bool := [[w!"and"], [w!"or"]].contains (wordsOf seg)
  let listed (seg : List PTok) : Bool := (wordsOf seg).all fun w => w.isEmpty || w == w!"and" || w == w!"or"
  let single (seg : List PTok) : Bool := match displaySides seg with | some ([_], .none) => true | _ => false
  unsegs (ss.zipIdx.map fun (s, i) =>
    if !s.1 || !shown s.2 || !(ss[i - 1]?).any (fun w => !w.1 && joins w.2) || !single s.2 then s else
    match ((ss.take (i - 1)).reverse.find? fun w => !w.1 && !listed w.2) with
    | some (_, front) => if ranged front then (true, ((displayAsText s.2).map (·.filter fun p => match p.tok with | .ref .label _ => false | _ => true)).getD s.2) else s
    | none => s)

def isRelTok (t : Tok) : Bool := match t with
  | .msym c => [60, 61, 62].contains c
  | .cmd n => [w!"coloneqq", w!"in", w!"notin", w!"le", w!"ge", w!"leq", w!"geq", w!"leqslant", w!"geqslant",
      w!"ne", w!"neq", w!"equiv", w!"sim", w!"simeq", w!"cong", w!"approx", w!"subset", w!"subseteq",
      w!"supset", w!"supseteq", w!"to", w!"mapsto", w!"ll", w!"gg", w!"lesssim", w!"gtrsim", w!"propto",
      w!"iff", w!"implies", w!"Rightarrow", w!"Leftrightarrow", w!"rightarrow", w!"longrightarrow",
      w!"longmapsto", w!"mid", w!"asymp", w!"prec", w!"succ"].contains n || strokedSigns.contains n
  | _ => false

/-- Whether a display says the same with its formulas in the line: one formula, alone or with words behind it, or a list with `and` before its last formula. Several formulas side by side, or a
range without words, are read as a display: `\[x>1,\qquad x\in\mathbb{Z}\]` has no word that says what the second formula is. -/
def wordsKept (seg : List PTok) : Bool := match displaySides seg with
  | some ([_], .none) | some ([_], .words _) => true
  | some (_, last) => last.opening.head? == some w!"and"
  | none => false

/-- Whether a display holds several equations side by side, and nothing else: `\[c=a+b,\qquad \gcd(a,b)=1\]`. -/
def onlyEquations (seg : List PTok) : Bool := match displaySides seg with
  | some (sides, .none) => sides.length > 1 && sides.all fun q =>
    let rels := (withTop 0 q).filterMap fun (p, top) => if top && isRelTok p.tok then some p.tok else none
    rels == [Tok.msym 61] || rels == [Tok.cmd w!"coloneqq"]
  | _ => false

/-- Whether the `i`-th piece of a sentence is a display of equations directly behind `let`, `Let \[c=a+b,\qquad \gcd(a,b)=1.\]`: each of them defines a name, or is a condition on letters in
force where it has an operation on its left side, as it is in the line. -/
def letEquations (ss : List (Bool × List PTok)) (i : Nat) : Bool :=
  i > 0 && (ss[i]?).any (fun s => s.1 && onlyEquations s.2) && match (((ss[i - 1]?).bind fun (s : Bool × List PTok) => s.2.getLast?).map PTok.tok : Option Tok) with
    | some (.word v) => [w!"let", w!"set", w!"put", w!"define", w!"take", w!"fix", w!"choose"].contains (Grammar.lower v)
    | _ => false

/-- `displaysInline`, for the displays that say the same there (`wordsKept`, `letEquations`). -/
def displaysAsLine (ts : List PTok) : List PTok :=
  let ss := segs ts
  ss.zipIdx.flatMap fun (s, i) => if s.1 && (wordsKept s.2 || letEquations ss i) then (displayAsText s.2).getD s.2 else s.2

/-- A formula in its parts: what opens it (with the labels of a display), its tokens without the
punctuation at their end, and what closes it. Not a display of several rows. -/
def openFormula (seg : List PTok) : Option (List PTok × List PTok × List PTok) := do
  let o ← seg.head?
  let c ← seg.getLast?
  let isLabel (p : PTok) : Bool := match p.tok with | .ref .label _ => true | _ => false
  let body := dropLast (seg.drop 1)
  let labels := body.filter isLabel
  let body := (withTop 0 body).filterMap fun (p, top) => if isLabel p || (top && p.tok == .msym 38) then none else some p
  if (withTop 0 body).any (fun (p, top) => top && p.tok == .csym 92) then none
  let isEnd (p : PTok) : Bool := [Tok.msym 44, .msym 46, .msym 59, .cmd w!"quad", .cmd w!"qquad"].contains p.tok
  let body := (body.reverse.dropWhile isEnd).reverse
  if body.isEmpty then none
  let close : List PTok := match c.tok with
    | .finish _ => [⟨.msym 46, c.pos, true⟩, c]
    | _ => [c]
  some (o :: labels, body, close)

/-- Split tokens at the first one outside brackets with `p`. -/
def splitTop (p : Tok → Bool) (ts : List PTok) : Option (List PTok × PTok × List PTok) :=
  let i := (withTop 0 ts).findIdx fun (t, top) => top && p t.tok
  match ts[i]? with
  | some t => some (ts.take i, t, ts.drop (i + 1))
  | none => none

def hasTopRel (ts : List PTok) : Bool := (withTop 0 ts).any fun (t, top) => top && isRelTok t.tok

/-- `$A$ and $B\iff C$` in the line: in print the arrow stands beside the words as `if and only if` does, and the sentence is read, or refused, as with these
words. Not after a comma (`$A$, and $B\iff C$`). -/
def arrowsOut (ts : List PTok) : List PTok :=
  let ss := segs ts
  unsegs (ss.zipIdx.map fun (s, i) =>
    if !s.1 || i == 0 then s else
    let ws := ((ss[i - 1]?).map (·.2.reverse)).getD []
    let ws := if ws.head?.any (isW · w!"that") then ws.drop 1 else ws
    let joined : Bool := ws.head?.any (isWs · [w!"and", w!"or"]) && !(ws.drop 1).head?.any (isP · 44) &&
      (ws.length > 1 || (i > 1 && (ss[i - 2]?).any fun p => p.1 && (hasTopRel p.2 || hasTopRel ((p.2.drop 1).dropLast))))
    if !joined then s else match s.2.head?, s.2.getLast? with
      | some o, some c => if o.tok != .mopen || c.tok != .mclose then s else match arrowsAsWords ((s.2.drop 1).dropLast) with
        | some b => (true, o :: b ++ [c])
        | none => s
      | _, _ => s)

/-- Letters separated by commas, without braces around them. -/
def lettersOf : List PTok → Option (List Tok)
  | [] => none
  | [t] => if (symKey t).isEmpty || isRelTok t.tok then none else some [t.tok]
  | t :: c :: rest =>
    if (symKey t).isEmpty || isRelTok t.tok || c.tok != .msym 44 then none else (lettersOf rest).map (t.tok :: ·)

/-- One token, or a group in braces, and what follows it. -/
def takeGroup (ts : List PTok) : Option (List PTok × List PTok) :=
  match ts with
  | [] => none
  | t :: rest =>
    if t.tok != .lbrace then some ([t], rest) else
    let rec close : Nat → List PTok → List PTok → Option (List PTok × List PTok)
      | _, _, [] => none
      | d, acc, u :: us =>
        if u.tok == .rbrace then (if d == 0 then some ((u :: acc).reverse, us) else close (d - 1) (u :: acc) us)
        else close (if u.tok == .lbrace then d + 1 else d) (u :: acc) us
    close 0 [t] rest

def unbrace (ts : List PTok) : List PTok := match ts with
  | t :: rest => if t.tok == .lbrace then dropLast rest else ts
  | [] => []

/-- The left side of a definition: the symbol with its subscript, its first token as a key, the
tokens of the subscript, and the letters it is applied to. -/
structure DefHead where
  name : List PTok
  key : Codes
  sub : List PTok
  args : List Tok

def defHead (ts : List PTok) : Option DefHead := do
  let t ← ts.head?
  let accents : List Codes := [w!"hat", w!"tilde", w!"bar", w!"widehat", w!"widetilde", w!"overline"]
  let symOf : Option (List PTok × List PTok) := match t.tok with
    | .cmd n => if Math.wFonts.contains n || accents.contains n then (takeGroup (ts.drop 1)).map (fun (g, r) => (t :: g, r))
        else if isRelTok t.tok then none else some ([t], ts.drop 1)
    | .mvar _ => some ([t], ts.drop 1)
    | _ => none
  let (sym, r) ← symOf
  let key := (sym.map symKey).foldr (· ++ ·) []
  let subOf : Option (List PTok × List PTok × List PTok) := match r with
    | u :: r' => if u.tok == .msym 95 then (takeGroup r').map (fun (g, r'') => (unbrace g, sym ++ u :: g, r''))
        else some ([], sym, r)
    | [] => some ([], sym, r)
  let (sub, name, r) ← subOf
  match r with
  | [] => some ⟨name, key, sub, []⟩
  | o :: r' =>
    if o.tok != .msym 40 || (r'.getLast?.map (·.tok)) != some (.msym 41) then none
    let args ← lettersOf (dropLast r')
    if args.eraseDups.length != args.length then none
    some ⟨name, key, sub, args⟩

/-- A range of a definition: the words before its formula, and the formula. -/
structure DefRange where
  words : List PTok
  math : List PTok

namespace DefRange

def letters (ts : List PTok) : List Tok := ts.filterMap fun p =>
  match p.tok with
  | .mvar _ => some p.tok
  | .cmd _ => if isRelTok p.tok then none else some p.tok
  | _ => none

/-- The letters that a range is about (`x,y` of `$x,y\in D$`). -/
def vars (r : DefRange) : List Tok :=
  letters ((inner r.math).takeWhile fun p => !isRelTok p.tok)

/-- The letters that the range uses beside its own. -/
def uses (r : DefRange) : List Tok := (letters (inner r.math)).filter (!r.vars.contains ·)

/-- `integer $n\ge1$` as `every integer $n\ge1$`, `integers $n,k\ge1$` as `all integers $n,k\ge1$`.
Not with words that say anything else (`some`, `sufficiently large`). -/
def print (r : DefRange) : Option (List PTok) := do
  let ws ← plainOf r.words
  let pos := (r.math.head?.map (·.pos)).getD 0
  let quants : List Codes := [w!"every", w!"each", w!"any", w!"all", w!"a", w!"an", w!"given", w!"fixed", w!"arbitrary"]
  let nouns := r.words.dropWhile fun p => isWs p quants
  let nw := ws.drop (r.words.length - nouns.length)
  let known : List Codes := [w!"real", w!"positive", w!"negative", w!"nonnegative", w!"non", [45], w!"integer", w!"integers",
    w!"number", w!"numbers", w!"natural", w!"rational", w!"complex", w!"reals", w!"nonzero", w!"even", w!"odd", w!"prime", w!"primes"]
  if !nw.all known.contains then none
  let plural := nw.getLast?.any fun w => w.getLast? == some 115
  some (W pos (if plural then w!"all" else w!"every") :: nouns ++ r.math)

end DefRange

/-- Words with which a definition starts, after the ranges before it. -/
def defVerbs : List Codes :=
  [w!"define", w!"let", w!"set", w!"put", w!"consider", w!"we", w!"the", w!"denote", w!"introduce"]

/-- The ranges at the start of `ss` (`$n\ge1$ and every real number $x$`), and what follows them.
A range without words after one with a noun may be about the same noun or not (`every integer
$n\ge1$ and $x>0$`): not read, unless it names its set. -/
def defRanges : Nat → Bool → List DefRange → List (Bool × List PTok) → Option (List DefRange × List (Bool × List PTok))
  | 0, _, _, _ => none
  | _, _, acc, [] => some (acc.reverse, [])
  | f + 1, first, acc, (true, m) :: rest =>
    if first then defRanges f false [⟨[], m⟩] rest else some (acc.reverse, (true, m) :: rest)
  | f + 1, first, acc, (false, ws) :: rest =>
    let r1 := match ws with | c :: r => if isP c 44 then r else ws | [] => ws
    let r2 := match r1 with | a :: r => if isW a w!"and" then r else r1 | [] => r1
    if !first && r2.length == ws.length then some (acc.reverse, (false, ws) :: rest) else
    if !first && r2.head?.any (isWs · defVerbs) then some (acc.reverse, (false, r2) :: rest) else
    match rest with
    | (true, m) :: rest' =>
      let r : DefRange := ⟨if first then ws else r2, m⟩
      let prevNoun := acc.head?.any fun p => p.words.any fun w => !isWs w [w!"every", w!"each", w!"any", w!"all"]
      let isIn := m.any (·.tok == .cmd w!"in")
      if r.words.isEmpty && prevNoun && !isIn then none else defRanges f false (r :: acc) rest'
    | _ => none

/-- What follows a definition: ranges (`for every integer $n\ge1$`, `, $x\in\mathbb{R}$`, `, where
$x\in[0,1]$`), a name (`denote the $n$th harmonic number`, `be the energy of $x$`), or nothing. -/
def defTail (rest : List (Bool × List PTok)) : Option (List DefRange) :=
  match rest with
  | [] => some []
  | (false, ws) :: more =>
    let r := match ws with | c :: r => if isP c 44 then r else ws | [] => ws
    let all (first : List PTok) : Option (List DefRange) :=
      match defRanges (more.length + 2) true [] (if first.isEmpty then more else (false, first) :: more) with
      | some (rs, []) => if rs.isEmpty then none else some rs
      | _ => none
    match r with
    | [] => if (more.head?.any fun m => m.2.any (·.tok == .cmd w!"in")) then all [] else none
    | w :: r' =>
      if isW w w!"for" then all r' else
      if isWs w [w!"where", w!"with"] && r'.isEmpty && (more.head?.any fun m => m.2.any (·.tok == .cmd w!"in")) then all [] else
      -- a name of the object: words and formulas that restrict nothing
      if isWs w [w!"denote", w!"denotes", w!"be"] && r'.head?.any (isW · w!"the") &&
          !(r' ++ unsegs more).any (fun p => isWs p (notInName ++ [w!"for", w!"unless", w!"except", w!"where", w!"in", w!"on", w!"over"]) || (match p.tok with
            | .punct _ | .begin _ | .finish _ | .ref _ _ => !p.math | _ => false)) then some []
      else none
  | _ => none

/-- `the energy`, `a function`: an article and up to four words that select and restrict nothing.
Not `the equation $x^2=2$`, whose formula defines nothing. -/
def defNoun (ws : List Codes) : Bool := match ws with
  | a :: r => [w!"the", w!"a", w!"an"].contains a && !r.isEmpty && r.length ≤ 4 &&
      !r.any fun w => (apposStops ++ notInName ++ [[44], w!"equation", w!"equations", w!"inequality", w!"identity", w!"problem",
        w!"system", w!"relation", w!"case", w!"condition", w!"constraint", w!"formula", w!"assumption", w!"be",
        w!"and", w!"or", w!"not", w!"following", w!"same", w!"set", w!"sets"]).contains w
  | [] => false

/-- The words that remain after the first of the prefixes that `ws` has. -/
def afterAny (ps : List (List Codes)) (ws : List Codes) : Option (List Codes) :=
  ps.findSome? fun p => if ws.take p.length == p then some (ws.drop p.length) else none

/-- Whether the tokens end with the end of a display. -/
def closesDisplay (ts : List PTok) : Bool := match ts.getLast? with
  | some p => (match p.tok with | .finish _ => true | _ => false)
  | none => false

/-- The sentence `For RANGES, define $LHS\coloneqq e$.` The ranges of the subscripts come first and
those of the arguments after them, as the definition has them; a range moves only if none uses
the letter of another. -/
def printDef (avoid : List Codes) (pos : Nat) (h : DefHead) (rs : List DefRange) (op : List PTok) (rhs cl : List PTok) :
    Option (List PTok) := do
  if avoid.contains h.key || hasTopRel rhs then none
  let subs ← if h.sub.isEmpty then some [] else (lettersOf h.sub).orElse fun _ => if rs.isEmpty then some [] else none
  let needs := subs ++ h.args
  let vars := rs.flatMap (·.vars)
  if vars.eraseDups.length != vars.length then none
  -- (an argument that a sentence before has introduced is not a new letter)
  if h.args.any fun a => !vars.contains a && avoid.contains (symKey ⟨a, pos, true⟩) then none
  let hidden := rs.filter fun r => !r.vars.any needs.contains
  let shown := (needs.filterMap fun n => rs.findIdx? fun r => r.vars.contains n).eraseDups.filterMap fun i => rs[i]?
  let sorted := hidden ++ shown
  let same := sorted.map (·.math) == rs.map (·.math)
  if !same && rs.any (fun r => r.uses.any vars.contains) then none
  let ranges ← sorted.mapM (·.print)
  let defn := op ++ h.name ++ (if h.args.isEmpty then [] else
      [⟨.msym 40, pos, true⟩] ++ ((h.args.map fun a => ([⟨a, pos, true⟩] : List PTok)).intersperse [⟨.msym 44, pos, true⟩]).flatten ++ [⟨.msym 41, pos, true⟩]) ++
    [⟨.cmd w!"coloneqq", pos, true⟩] ++ rhs ++ cl
  let stop : List PTok := if closesDisplay cl then [] else [period pos]
  match ranges with
  | [] => some ([W pos w!"Define"] ++ defn ++ stop)
  | r :: more => some (W pos w!"For" :: r ++ more.flatMap (W pos w!"and" :: ·) ++ [comma pos, W pos w!"define"] ++ defn ++ stop)

/-- `$x\in D$` as a range. -/
def inRange (pos : Nat) (x : Tok) (d : List PTok) : DefRange :=
  ⟨[], [⟨.mopen, pos, true⟩, ⟨x, pos, true⟩, ⟨.cmd w!"in", pos, true⟩] ++ d ++ [⟨.mclose, pos, true⟩]⟩

/-- `\mathbb{R}`, with or without braces. -/
def isReals (ts : List PTok) : Bool := (ts.map (·.tok)).filter (fun t => t != .lbrace && t != .rbrace) == [.cmd w!"mathbb", .mvar 82]

/-- The definition in the formula `m` (`$f(x)=e$`, `$f(x)=e,\ x\in D$`) with the ranges `rs`. -/
def formulaDef (avoid : List Codes) (pos : Nat) (rs : List DefRange) (m : List PTok) (same : Option (List PTok) := none) :
    Option (List PTok) := do
  let (op, body, cl) ← openFormula m
  let (l, eq, r) ← splitTop isRelTok body
  if !(eq.tok == .msym 61 || eq.tok == .cmd w!"coloneqq") then none
  let h ← defHead l
  let bare (ts : List PTok) : List Tok := (ts.map (·.tok)).filter fun t => t != .lbrace && t != .rbrace
  if same.any (fun n => bare n != bare h.name) then none
  let isSpace (p : PTok) : Bool := match p.tok with | .cmd n => [w!"quad", w!"qquad"].contains n | .csym _ => true | _ => false
  match splitTop (· == .msym 44) r with
  | none => printDef avoid pos h rs op r cl
  | some (e, _, more) =>
    let more := more.dropWhile isSpace
    let (x, i, d) ← splitTop isRelTok more
    let out : Option (List PTok) := match x with
      | [x] => if (symKey x).isEmpty || hasTopRel d || i.tok != .cmd w!"in" then none
          else printDef avoid pos h (rs ++ [inRange pos x.tok d]) op e cl
      | _ => none
    out

/-- Words at the start of a sentence of the running text that say nothing about its definition. -/
def defLeads : List (List Codes) :=
  [[w!"recall", w!"that"], [w!"throughout", w!"the", w!"paper", [44]], [w!"throughout", w!"this", w!"paper", [44]],
   [w!"throughout", w!"the", w!"article", [44]], [w!"throughout", w!"this", w!"article", [44]],
   [w!"throughout", w!"this", w!"section", [44]], [w!"throughout", w!"the", w!"paper"], [w!"throughout", w!"this", w!"paper"],
   [w!"throughout", [44]], [w!"from", w!"now", w!"on", [44]], [w!"in", w!"what", w!"follows", [44]],
   [w!"in", w!"this", w!"section", [44]], [w!"in", w!"this", w!"paper", [44]], [w!"as", w!"usual", [44]],
   [w!"now", [44]], [w!"now"], [w!"next", [44]], [w!"first", [44]], [w!"here", [44]], [w!"here"], [w!"also", [44]], [w!"finally", [44]]]

/-- A definition in other words, as the sentence `For RANGES, define $f(x)\coloneqq e$.` `avoid` has
the symbols that are defined or bound here: a formula about one of them is a statement. -/
def defForm (avoid : List Codes) (toks : List PTok) : Option (List PTok) := do
  let pos := (toks.head?.map (·.pos)).getD 0
  let body := match toks.getLast? with | some l => if isP l 46 then dropLast toks else toks | none => toks
  let body := match (segs body).head? with
    | some (false, ws) => (match (plainOf ws).bind (afterAny defLeads) with
        | some r => body.drop (ws.length - r.length)
        | none => body)
    | _ => body
  let (pre, ss) ← match body with
    | t :: r => if isW t w!"for" then defRanges (r.length + 2) true [] (segs r) else some ([], segs body)
    | [] => none
  let ((lead, m1), rest) ← match ss with
    | (false, ws) :: (true, m) :: rest => some ((ws, m), rest)
    | (true, m) :: rest => some (([], m), rest)
    | _ => none
  let lead ← plainOf lead
  let adv (v : Codes) : List (List Codes) := [[w!"we", v], [w!"we", w!"now", v], [w!"we", w!"also", v], [w!"we", w!"then", v], [v]]
  let assigns := adv w!"define" ++ adv w!"set" ++ adv w!"put" ++ adv w!"let" ++ adv w!"introduce"
  let considers := adv w!"consider" ++ [[w!"we", w!"shall", w!"consider"], [w!"we", w!"will", w!"consider"]]
  -- `$c$ denotes the number $e$`
  let denotes : Option (List PTok) := do
    if !(lead.isEmpty || defNoun lead) then none
    let (ws, m2, more) ← match rest with | (false, ws) :: (true, m2) :: more => some (ws, m2, more) | _ => none
    let ws ← plainOf ws
    let ws ← afterAny [[w!"denotes"], [w!"stands", w!"for"]] ws
    if !(ws.isEmpty || (ws.head? == some w!"the" && defNoun ws)) then none
    let (_, n, _) ← openFormula m1
    let h ← defHead n
    let (op, e, cl) ← openFormula m2
    printDef avoid pos h (pre ++ (← defTail more)) op e cl
  -- `We denote $e$ by $f(x)$`, `Denote by $f(x)$ the quantity $e$`
  let denoteBy : Option (List PTok) := do
    let ws ← afterAny (adv w!"denote") lead
    let (ws2, m2, more) ← match rest with | (false, ws2) :: (true, m2) :: more => some (ws2, m2, more) | _ => none
    let ws2 ← plainOf ws2
    let (nm, e) ← if (ws.isEmpty || defNoun ws) && ws2 == [w!"by"] then some (m2, m1)
      else if ws == [w!"by"] && ws2.head? == some w!"the" && defNoun ws2 then some (m1, m2) else none
    let (_, n, _) ← openFormula nm
    let h ← defHead n
    let (op, e, cl) ← openFormula e
    printDef avoid pos h (pre ++ (← defTail more)) op e cl
  -- `Define $f(x)=e$`, `Consider the function $f(x)=e$`
  let direct : Option (List PTok) := do
    let ok := match afterAny assigns lead with
      | some r => r.isEmpty || defNoun r || (r.getLast? == some w!"by" && defNoun (dropLast r))
      | none => (afterAny considers lead).any defNoun ||
        -- `The energy is defined by $E(x)=x^2$`
        ([[w!"is", w!"defined", w!"by"], [w!"are", w!"defined", w!"by"], [w!"is", w!"given", w!"by"], [w!"are", w!"given", w!"by"]].any fun v =>
          lead.length > 3 && lead.drop (lead.length - 3) == v && defNoun (lead.take (lead.length - 3)))
    if !ok then none
    -- `… on $[0,1]$`: the set of the one argument
    let onSet (d : List PTok) (more : List (Bool × List PTok)) : Option (List DefRange) := do
      let (_, d, _) ← openFormula d
      let (_, b, _) ← openFormula m1
      let (l, _, _) ← splitTop isRelTok b
      let h ← defHead l
      let tail ← defTail more
      if hasTopRel d || h.args.length != 1 then none else some ((h.args.map fun x => inRange pos x d) ++ tail)
    let after : Option (List DefRange) := match rest with
      | (false, [o]) :: (true, d) :: more => if isW o w!"on" then onSet d more else defTail rest
      | _ => defTail rest
    formulaDef avoid pos (pre ++ (← after)) m1
  -- `Let $f$ be the function on $D$ given by $f(x)=e$`, `The map $f\colon D\to\mathbb{R}$ is defined by …`
  let named : Option (List PTok) := do
    let (_, n, _) ← openFormula m1
    let isColon (t : Tok) : Bool := t == .msym 58 || t == .cmd w!"colon"
    let (name, dom) ← match splitTop isColon n with
      | none => some (n, none)
      | some (f, _, sig) => do
        let (d, _, c) ← splitTop (fun t => t == .cmd w!"to" || t == .cmd w!"rightarrow") sig
        if hasTopRel d || !isReals c then none else some (f, some d)
    let h ← defHead name
    if !h.args.isEmpty then none
    let isLet := (afterAny (adv w!"let") lead).any fun r => r.isEmpty || defNoun r
    let isSubj := defNoun lead
    let isVerb := (afterAny (assigns ++ considers) lead).any fun r => r.isEmpty || defNoun r
    let (ws, rest) ← match rest with | (false, ws) :: rest => some (← plainOf ws, rest) | _ => none
    let ws ← if isLet && ws.head? == some w!"be" then some (ws.drop 1)
      else if isSubj && ws.head? == some w!"is" then some (ws.drop 1)
      else if isVerb && !isLet then some ws else none
    let givens : List (List Codes) := [[w!"defined", w!"by"], [w!"given", w!"by"], [w!"by"], [w!"defined", w!"as"], [w!"with"]].take 4
    -- the noun, and the set after `on`
    let noun := ws.takeWhile fun w => !([w!"on", w!"defined", w!"given", w!"by"].contains w)
    if !(noun.isEmpty || defNoun noun) then none
    let ws := ws.drop noun.length
    let (dom, ws, rest) ← if ws == [w!"on"] || ws == [w!"defined", w!"on"] then
        match dom, rest with
        | none, (true, d) :: (false, ws') :: rest' => do
          let (_, d, _) ← openFormula d
          if hasTopRel d then none else some (some d, ← plainOf ws', rest')
        | _, _ => none
      else some (dom, ws, rest)
    if !(givens.contains ws || (ws.isEmpty && !noun.isEmpty)) then none
    let (m2, more) ← match rest with | (true, m2) :: more => some (m2, more) | _ => none
    let (op, b, cl) ← openFormula m2
    match splitTop (fun t => t == .cmd w!"mapsto" || t == .cmd w!"longmapsto") b with
    | some (x, _, e) =>
      -- `the map $x\mapsto e$ on $D$`
      let x ← match x with | [x] => if (symKey x).isEmpty then none else some x.tok | _ => none
      let (dom, more) ← match dom, more with
        | none, (false, [o]) :: (true, d) :: more' => do
          let (_, d, _) ← openFormula d
          if !isW o w!"on" || hasTopRel d then none else some (some d, more')
        | d, more => some (d, more)
      printDef avoid pos { h with args := [x] } (pre ++ (dom.map (inRange pos x)).toList ++ (← defTail more)) op e cl
    | none =>
      let (l, _, _) ← splitTop isRelTok b
      let h2 ← defHead l
      let tail ← defTail more
      let given ← match dom with
        | none => some []
        | some d => (match h2.args with
          | [x] =>
            -- (`for $x\in D$` after a function on the same set)
            if tail.any (fun r => r.vars == [x]) then
              (if tail.any (fun r => (inner r.math).map (·.tok) == [x, .cmd w!"in"] ++ d.map (·.tok)) then some [] else none)
            else some [inRange pos x d]
          | _ => none)
      formulaDef avoid pos (pre ++ given ++ tail) m2 (some h.name)
  denotes <|> denoteBy <|> direct <|> named

/-- `the set of all real numbers $x$ with $x^2<2$` after a symbol that it defines (`Let $A$ denote
…`, `Write $A$ for …`, `Denote by $A$ …`, `Define $A$ to be …`), as `Define $A\coloneqq\{x\in\mathbb{R}:x^2<2\}$.` -/
def setForm (avoid : List Codes) (toks : List PTok) : Option (List PTok) := do
  let pos := (toks.head?.map (·.pos)).getD 0
  let body := match toks.getLast? with | some l => if isP l 46 then dropLast toks else toks | none => toks
  let (lead, m1, mid, x, cond, c) ← match segs body with
    | [(false, l), (true, m), (false, mid), (true, x), (false, cond), (true, c)] => some (l, m, mid, x, cond, c)
    | _ => none
  let lead ← plainOf lead
  let mid ← plainOf mid
  let set ← if [[w!"let"], [w!"we", w!"let"]].contains lead then afterAny [[w!"denote"], [w!"be"]] mid
    else if [[w!"write"], [w!"we", w!"write"]].contains lead then afterAny [[w!"for"]] mid
    else if [[w!"denote", w!"by"], [w!"we", w!"denote", w!"by"]].contains lead then some mid
    else if [[w!"define"], [w!"we", w!"define"]].contains lead then afterAny [[w!"to", w!"be"], [w!"as"]] mid
    else none
  let np ← afterAny [[w!"the", w!"set", w!"of", w!"all"], [w!"the", w!"set", w!"of", w!"those"], [w!"the", w!"set", w!"of"]] set
  let cond ← plainOf cond
  if ![[w!"with"], [w!"such", w!"that"], [w!"for", w!"which"], [w!"satisfying"], [w!"where"]].dropLast.contains cond then none
  let (_, a, _) ← openFormula m1
  let h ← defHead a
  if !h.args.isEmpty || !h.sub.isEmpty || avoid.contains h.key then none
  let (_, xb, _) ← openFormula x
  let (_, cb, _) ← openFormula c
  let t (k : Tok) : PTok := ⟨k, pos, true⟩
  let bb (c : Nat) : List PTok := [t (.cmd w!"mathbb"), t .lbrace, t (.mvar c), t .rbrace]
  let (v, d) ← match xb with
    | [v] =>
      if np == [w!"real", w!"numbers"] || np == [w!"reals"] then some (v, bb 82)
      else if np == [w!"integers"] then some (v, bb 90)
      else if np == [w!"rational", w!"numbers"] || np == [w!"rationals"] then some (v, bb 81) else none
    | v :: i :: d => if np.isEmpty && i.tok == .cmd w!"in" && !hasTopRel d then some (v, d) else none
    | [] => none
  if (symKey v).isEmpty || avoid.contains (symKey v) || !cb.any (·.tok == v.tok) then none
  some ([W pos w!"Define", ⟨.mopen, pos, true⟩] ++ h.name ++ [t (.cmd w!"coloneqq"), t (.csym 123), v, t (.cmd w!"in")] ++ d ++
    [t (.msym 58)] ++ cb ++ [t (.csym 125), ⟨.mclose, pos, true⟩, period pos])

/-- `n` as `n-k` in a formula: `{n-k}` after `_` and `^`, `(n-k)` elsewhere, and `{n+j}` as
`{n+j-k}` (a number and `n`). -/
def shiftIndex (n : Tok) (k : Nat) : Nat → Tok → List PTok → List PTok
  | 0, _, ts => ts
  | _, _, [] => []
  | f + 1, prev, t :: rest =>
    let at_ (c : Tok) : PTok := ⟨c, t.pos, true⟩
    if t.tok != n || k == 0 then t :: shiftIndex n k f t.tok rest else
    let less := [t, at_ (.msym 45), at_ (.mnum k)]
    let plain := if prev == .msym 95 || prev == .msym 94 then [at_ .lbrace] ++ less ++ [at_ .rbrace]
      else [at_ (.msym 40)] ++ less ++ [at_ (.msym 41)]
    match rest with
    | p :: j :: c :: rest' =>
      match j.tok with
      | .mnum i =>
        if p.tok == .msym 43 && (prev == .lbrace || prev == .msym 40) && (c.tok == .rbrace || c.tok == .msym 41) then
          (if i == k then [t] else if i < k then [t, at_ (.msym 45), at_ (.mnum (k - i))] else [t, at_ (.msym 43), at_ (.mnum (i - k))]) ++
            c :: shiftIndex n k f c.tok rest'
        else plain ++ shiftIndex n k f n rest
      | _ => plain ++ shiftIndex n k f n rest
    | _ => plain ++ shiftIndex n k f n rest

/-- `Let $(a_n)_{n\ge1}$ be the sequence defined by $a_1=1$ and $a_{n+1}=2a_n$ for $n\ge1$.`: the
first values, and the recursion with the index of its left side as the variable (`For every
integer $n\ge2$, define $a_n\coloneqq2a_{n-1}$.`). -/
def recursionForm (avoid : List Codes) (toks : List PTok) : Option (List (List PTok)) := do
  let pos := (toks.head?.map (·.pos)).getD 0
  let body := match toks.getLast? with | some l => if isP l 46 then dropLast toks else toks | none => toks
  let (lead, m1, ws, rest) ← match segs body with
    | (false, l) :: (true, m) :: (false, ws) :: rest => some (l, m, ws, rest)
    | _ => none
  let lead ← plainOf lead
  let ws ← plainOf ws
  let by_ : List (List Codes) := [[w!"defined", w!"by"], [w!"given", w!"by"], [w!"defined", w!"recursively", w!"by"],
    [w!"given", w!"recursively", w!"by"], [w!"recursively", w!"defined", w!"by"], [w!"by"], [w!"recursively", w!"by"],
    [w!"with"], [w!"satisfying"]].take 7
  let ok := (([[w!"let"], [w!"let", w!"the", w!"sequence"]].contains lead &&
        (afterAny [[w!"be", w!"the", w!"sequence"], [w!"be", w!"the", w!"sequence", w!"of", w!"real", w!"numbers"], [w!"be"]] ws).any by_.contains)) ||
    ([[w!"define"], [w!"we", w!"define"], [w!"define", w!"the", w!"sequence"], [w!"define", w!"a", w!"sequence"],
      [w!"we", w!"define", w!"the", w!"sequence"], [w!"we", w!"define", w!"a", w!"sequence"], [w!"consider", w!"the", w!"sequence"]].contains lead && by_.contains ws) ||
    (lead == [w!"the", w!"sequence"] && (afterAny [[w!"is"]] ws).any by_.contains)
  if !ok then none
  -- `(a_n)`, `(a_n)_{n\ge1}`, `a_n`
  let (_, s, _) ← openFormula m1
  let (term, range) ← match s with
    | o :: r =>
      if o.tok == .msym 40 then do
        let i := r.findIdx (·.tok == .msym 41)
        if i == r.length then none
        match r.drop (i + 1) with
        | [] => some (r.take i, none)
        | u :: g => if u.tok != .msym 95 then none else do
            let (g, []) ← takeGroup g | none
            some (r.take i, some (unbrace g))
      else some (s, none)
    | [] => none
  let h ← defHead term
  let n ← match h.sub with | [n] => (match n.tok with | .mvar _ => some n.tok | _ => none) | _ => none
  if !h.args.isEmpty || avoid.contains h.key then none
  -- the equations, joined by commas and `and`, and the range after them
  let rec eqs : Nat → List (List PTok) → List (Bool × List PTok) → Option (List (List PTok) × List (Bool × List PTok))
    | f + 1, acc, (true, m) :: rest =>
      (match rest with
       | (false, ws) :: more =>
         let r1 := match ws with | c :: r => if isP c 44 then r else ws | [] => ws
         let r2 := match r1 with | a :: r => if isW a w!"and" then r else r1 | [] => r1
         if r2.isEmpty then eqs f (m :: acc) more else some ((m :: acc).reverse, rest)
       | _ => some ((m :: acc).reverse, rest))
    | _, _, _ => none
  let (es, after) ← eqs (rest.length + 1) [] rest
  let tail ← defTail after
  let step ← es.getLast?
  let bases := dropLast es
  if bases.isEmpty then none
  -- (the lower bound of a range `$n\ge N$` of integers)
  let bound (ts : List PTok) : Option Nat := match (ts.map (·.tok) : List Tok) with
    | [v, .cmd c, .mnum k] => if v == n && (c == w!"ge" || c == w!"geq") then some k else none
    | [v, .msym 62, .mnum k] => if v == n then some (k + 1) else none
    | _ => none
  let index (e : List PTok) : Option (List PTok × List PTok × List PTok × List PTok) := do
    let (op, b, cl) ← openFormula e
    let (l, eq, r) ← splitTop isRelTok b
    let g ← defHead l
    if !(eq.tok == .msym 61 || eq.tok == .cmd w!"coloneqq") || g.key != h.key || !g.args.isEmpty || hasTopRel r then none
    some (op, g.sub, r, cl)
  let (op, sub, r, cl) ← index step
  let k ← match (sub.map (·.tok) : List Tok) with
    | [v] => if v == n then some 0 else none
    | [v, .msym 43, .mnum k] => if v == n then some k else none
    | _ => none
  -- (a step holds for every integer from a start on: not `for every prime $n\ge1$`)
  let whole (r : DefRange) (start : Nat) : Bool :=
    let quants : List Codes := [w!"every", w!"each", w!"any", w!"all", w!"a", w!"an", w!"given", w!"fixed", w!"arbitrary"]
    match plainOf r.words with
    | none => false
    | some ws =>
      let ws := ws.filter (!quants.contains ·)
      [[], [w!"integer"], [w!"integers"], [w!"nonnegative", w!"integer"], [w!"nonnegative", w!"integers"], [w!"non", [45], w!"negative", w!"integer"],
        [w!"non", [45], w!"negative", w!"integers"]].contains ws ||
      (start ≥ 1 && [[w!"positive", w!"integer"], [w!"positive", w!"integers"], [w!"natural", w!"number"], [w!"natural", w!"numbers"]].contains ws)
  let N ← match tail with
    | [r] => (bound (inner r.math)).filter (whole r)
    | [] => if k == 0 then none else range.bind bound
    | _ => none
  let end_ (c : List PTok) : List PTok := if closesDisplay c then [] else [period pos]
  let t (c : Tok) : PTok := ⟨c, pos, true⟩
  let sym := h.name.take (h.name.length - 1)
  let sym := if (sym.getLast?.map (·.tok)) == some (.msym 95) then sym else h.name.takeWhile (·.tok != .msym 95) ++ [t (.msym 95)]
  let firsts ← bases.mapM fun e => do
    let (op, sub, r, cl) ← index e
    match sub with
    | [j] => (match j.tok with
        | .mnum _ => some ([W pos w!"Set"] ++ op ++ sym ++ [j, t (.cmd w!"coloneqq")] ++ r ++ cl ++ end_ cl)
        | _ => none)
    | _ => none
  some (firsts ++ [[W pos w!"For", W pos w!"every", W pos w!"integer", ⟨.mopen, pos, true⟩, t n, t (.cmd w!"ge"), t (.mnum (N + k)),
      ⟨.mclose, pos, true⟩, comma pos, W pos w!"define"] ++ op ++ sym ++ [t n, t (.cmd w!"coloneqq")] ++ shiftIndex n k (r.length + 1) (.msym 61) r ++ cl ++ end_ cl])

/-- The other wordings of a definition: each is matched as a whole, so nothing of it is lost. -/
def definitionForms (avoid : List Codes) (toks : List PTok) : List (List (List PTok)) :=
  (((defForm avoid toks).map ([·])).toList ++ ((setForm avoid toks).map ([·])).toList ++ (recursionForm avoid toks).toList).filter (· != [toks])

/-! ### Statements in other words

Wordings of the statement of a result that are read as one or more other sentences: `Fix a real
number $x$ and an integer $n$.`, `The equation $x^3=2$ has a unique real solution.`, `$n$ is even
if $n^2$ is even, and odd if $n^2$ is odd.` They are tried only for a sentence that has no other
reading, so no sentence that is read changes its meaning. -/

/-- Phrases at the start of a statement that say nothing about it. (`In this case,` refers to a
case, and `Equivalently,` claims an equivalence: they are not among them.) -/
def statementLeads : List (List Codes) :=
  [[w!"in", w!"fact", [44]], [w!"clearly", [44]], [w!"obviously", [44]], [w!"of", w!"course", [44]],
   [w!"on", w!"the", w!"other", w!"hand", [44]], [w!"as", w!"a", w!"consequence", [44]], [w!"as", w!"a", w!"result", [44]],
   [w!"it", w!"is", w!"well", w!"known", w!"that"], [w!"it", w!"is", w!"well", [45], w!"known", w!"that"],
   [w!"it", w!"is", w!"known", w!"that"], [w!"it", w!"is", w!"easy", w!"to", w!"see", w!"that"],
   [w!"it", w!"is", w!"clear", w!"that"], [w!"we", w!"prove", w!"that"], [w!"we", w!"show", w!"that"],
   [w!"note", w!"that"], [w!"recall", w!"that"], [w!"observe", w!"that"]]

/-- A sentence without its period. -/
def sentenceBody (toks : List PTok) : List PTok :=
  match toks.getLast? with | some l => if isP l 46 then dropLast toks else toks | none => toks

/-- The sentence after one of the phrases `ps`, if it starts with one. -/
def afterLead (ps : List (List Codes)) (ts : List PTok) : Option (List PTok) :=
  match (segs ts).head? with
  | some (false, ws) =>
    -- (the plain tokens at the start)
    let front := ws.takeWhile fun p => match p.tok with | .word _ => !p.math | .punct c => c == 44 || c == 45 | _ => false
    ((plainOf front).bind (afterAny ps)).map fun r => ts.drop (front.length - r.length)
  | _ => none

/-- `For every integer $n$,` and `Then` at the start of a statement, and what follows them. -/
def binderFront (ts : List PTok) : List PTok × List PTok :=
  let ts := match ts with | t :: r => if isW t w!"then" then r else ts | [] => ts
  match ts with
  | t :: rest =>
    if !isW t w!"for" then ([], ts) else
    let pre := rest.takeWhile (fun p => !isP p 44)
    if pre.length == rest.length || !pre.any (·.tok == .mopen) then ([], ts)
    else (t :: pre ++ [comma t.pos], rest.drop (pre.length + 1))
  | [] => ([], [])

/-- `binderFront`, also of a range without a comma in front of `the`: `For every $x\in\mathbb{R}$ the series $E(x)=e$ converges, and …`. -/
def rangeFront (ts : List PTok) : List PTok × List PTok :=
  match segs (match ts with | t :: r => if isW t w!"then" then r else ts | [] => ts) with
  | (false, q) :: (true, m) :: (false, t :: r) :: more =>
    if q.head?.any (isW · w!"for") && isW t w!"the" then (q ++ m ++ [comma t.pos], t :: r ++ unsegs more) else binderFront ts
  | _ => binderFront ts

/-- Letters of a formula that no word or sentence before has bound: its unknown. The number `e` in
`e^x` is none. -/
def unknowns (avoid : List Codes) (bound : List Tok) : List PTok → List Tok
  | [] => []
  | t :: rest =>
    let more := unknowns avoid bound rest
    match t.tok with
    | .mvar c =>
      if (c == 101 && rest.head?.any (·.tok == .msym 94)) || avoid.contains [c] || bound.contains t.tok then more
      else t.tok :: more.filter (· != t.tok)
    | _ => more

def formulaOf (pos : Nat) (ts : List PTok) : List PTok := [⟨.mopen, pos, true⟩] ++ ts ++ [⟨.mclose, pos, true⟩]

def wordsAt (pos : Nat) (ws : List Codes) : List PTok := ws.map fun w => if w == [44] then comma pos else W pos w

/-- `The equation $L=R$ has a unique solution $x\in D$.` (`exactly one real solution`, `no solution
in $D$`, `a positive real solution`): how many objects there are with the equation. A condition
after it (`if $a<0$`, `if and only if $a\ge0$`) stays, unless it names the unknown. The kind of
the solutions is said, by a noun or by a set, and the unknown is the letter that is named or the
one letter of the equation that nothing binds. `$x^2+1$ has no real zeros`, `… a real root`: the
same for the equation `E=0`, only for `no` and `a`, which do not depend on multiplicities. -/
def solutionForm (avoid : List Codes) (body : List PTok) : Option (List PTok) := do
  let pos := (body.head?.map (·.pos)).getD 0
  let (pre, b) := binderFront body
  let bound := ((segs pre).filter (·.1)).flatMap fun s => DefRange.vars ⟨[], s.2⟩
  let (lead, m, ws, rest) ← match segs b with
    | (false, l) :: (true, m) :: (false, ws) :: rest => some (l, m, ws, rest)
    | (true, m) :: (false, ws) :: rest => some ([], m, ws, rest)
    | _ => none
  let lead ← plainOf lead
  let ws ← plainOf ws
  let (_, eq, _) ← openFormula m
  let ws ← afterAny [[w!"has"], [w!"admits"], [w!"possesses"]] ws
  -- (the condition: the words from the first `if` on)
  let isIf (w : Codes) : Bool := [w!"if", w!"when", w!"whenever"].contains w
  let isIfWord (p : PTok) : Bool := isWs p [w!"when", w!"whenever"]
  let trail (rs : List (Bool × List PTok)) (k : Nat) : List PTok := match rs with
    | (f, x) :: more => (if f then x else x.drop k) ++ unsegs more
    | [] => []
  let (ws, rest, cond) : List Codes × List (Bool × List PTok) × List PTok :=
    if ws.any isIf then
      let k := (ws.takeWhile (!isIf ·)).length
      (ws.take k, [], wordsAt pos (ws.drop k) ++ unsegs rest)
    else match rest with
      | (true, d) :: (false, x) :: more =>
        if x.head?.any (fun p => isWs p [w!"if", w!"when", w!"whenever"]) then (ws, [(true, d)], trail ((false, x) :: more) 0) else (ws, rest, [])
      | _ => (ws, rest, [])
  let one : List (List Codes) := [[w!"a", w!"unique"], [w!"exactly", w!"one"], [w!"one", w!"and", w!"only", w!"one"], [w!"precisely", w!"one"]]
  let isEq := lead == [w!"the", w!"equation"]
  let isZero := [[], [w!"the", w!"polynomial"], [w!"the", w!"function"]].contains lead
  if !(isEq || isZero) then none
  let (quant, r) ← match afterAny one ws with
    | some r => if isEq then some ([w!"exactly", w!"one"], r) else none
    | none => match afterAny [[w!"no"]] ws with
      | some r => some ([w!"no"], r)
      | none => (afterAny [[w!"at", w!"least", w!"one"], [w!"a"], [w!"an"]] ws).map (([w!"a"], ·))
  let i := r.findIdx fun w => [w!"solution", w!"solutions", w!"root", w!"roots", w!"zero", w!"zeros", w!"zeroes"].contains w
  let w ← r[i]?
  if isZero && (w == w!"solution" || w == w!"solutions") then none
  let kind := r.take i
  let noun ← if kind.isEmpty then some none
    else if [[w!"real"], [w!"positive", w!"real"], [w!"negative", w!"real"]].contains kind then some (some (kind ++ [w!"number"]))
    else if [[w!"integer"], [w!"positive", w!"integer"]].contains kind then some (some kind) else none
  -- what follows: the letter, its set, or `in D`
  let (letter, dom) ← match r.drop (i + 1), rest with
    | [], [] => some (none, none)
    | [], [(true, x)] => do
      let (_, x, _) ← openFormula x
      match x with
      | [x] => some (some x.tok, none)
      | x :: i :: d => if i.tok == .cmd w!"in" && !hasTopRel d then some (some x.tok, some d) else none
      | [] => none
    | [w], [(true, d)] => do
      let (_, d, _) ← openFormula d
      if (w == w!"in" || w == w!"on") && !hasTopRel d then some (none, some d) else none
    | _, _ => none
  if noun.isNone && dom.isNone then none
  let free := unknowns avoid bound eq
  let x ← match letter with
    | some x => if free.contains x && free.length == 1 then some x else none
    | none => match free with | [x] => some x | _ => none
  if cond.any (·.tok == x) then none
  -- (`$x^2+a$ has no real zeros whenever $a>0$.`: the condition is one on the whole statement, as with `if`)
  let cond := match cond with | c :: r => if isIfWord c then W c.pos w!"if" :: r else cond | [] => []
  let t (k : Tok) : PTok := ⟨k, pos, true⟩
  let eq ← if isEq then (splitTop isRelTok eq).bind fun (_, s, r) => if s.tok == .msym 61 && !hasTopRel r then some eq else none
    else if hasTopRel eq || eq.length < 2 then none else some (eq ++ [t (.msym 61), t (.mnum 0)])
  let q := match quant, noun with
    | [_], some (n :: _) => if quant == [w!"a"] && n == w!"integer" then [w!"an"] else quant
    | _, _ => quant
  -- (`there is $x\in D$ such that`: without a noun, no article)
  let q := if q == [w!"a"] && noun.isNone then [] else q
  some (pre ++ wordsAt pos ([w!"there", w!"is"] ++ q ++ (noun.getD [])) ++
    formulaOf pos ([t x] ++ (dom.map fun d => t (.cmd w!"in") :: d).getD []) ++ wordsAt pos [w!"such", w!"that"] ++ formulaOf pos eq ++ cond ++ [period pos])

/-- `if and only if` and `exactly when` as one word, `iff`. -/
def iffWord (ts : List PTok) : List PTok := go 0 ts
where
  go : Nat → List PTok → List PTok
    | _, [] => []
    | k + 1, _ :: r => go k r
    | 0, a :: r =>
      let ahead (ws : List Codes) : Bool := ws.length ≤ r.length && (ws.zip r).all fun (w, p) => isW p w
      if isW a w!"if" && ahead [w!"and", w!"only", w!"if"] then { a with tok := .word w!"iff" } :: go 3 r
      else if isWs a [w!"exactly", w!"precisely"] && (ahead [w!"when"] || ahead [w!"if"]) then { a with tok := .word w!"iff" } :: go 1 r
      else a :: go 0 r

/-- `$n$ is even if A, and odd if B`: `If A, then $n$ is even.` and `If B, then $n$ is odd.` Also
with `has` (`$P$ has no real zeros when A and exactly one real zero when B`), with the verb twice (`and is odd if B`), and
with equivalences (`$n$ is even if and only if A, and odd if and only if B`). -/
def casesForm (sentence : List PTok) : Option (List (List PTok)) := do
  let body := iffWord sentence
  let pos := (body.head?.map (·.pos)).getD 0
  let (pre, b) := binderFront body
  let i := b.findIdx fun p => isWs p [w!"is", w!"are", w!"has"]
  let verb ← b[i]?
  let has := isW verb w!"has"
  let subj := b.take i
  if !(match segs subj with | [(true, _)] => true | _ => false) then none
  let isIf (p : PTok) : Bool := isWs p [w!"if", w!"when", w!"whenever", w!"iff"]
  let adj (ts : List PTok) : Bool := !ts.isEmpty && ts.length ≤ (if has then 6 else 4) && ts.all fun p => match p.tok with
    | .word _ => !p.math && !isWs p [w!"only", w!"and", w!"or", w!"not", w!"either", w!"neither", w!"both", w!"the", w!"equal", w!"is", w!"are", w!"has"] &&
      (has || !isWs p [w!"a", w!"an"])
    | _ => false
  let r := b.drop (i + 1)
  let j := r.findIdx isIf
  let a1 := r.take j
  if !adj a1 || (has && !adj (a1.drop 1)) then none
  let link1 ← r[j]?
  let r2 := r.drop (j + 1)
  if (r2.filter isIf).length != 1 then none
  let k := r2.findIdx isIf
  let link2 ← r2[k]?
  let front := r2.take k
  let cond2 := r2.drop (k + 1)
  -- the last `and` before the second `if`
  let back := front.reverse.takeWhile fun p => !isW p w!"and"
  let a2 := back.reverse
  let a2 := if a2.head?.any (·.tok == verb.tok) then a2.drop 1 else a2
  if !adj a2 || back.length == front.length then none
  let cond1 := front.take (front.length - back.length - 1)
  let cond1 := match cond1.getLast? with | some c => if isP c 44 then dropLast cond1 else cond1 | none => cond1
  if cond1.isEmpty || cond2.isEmpty || (cond1 ++ cond2).any (fun p => isWs p [w!"then", w!"only", w!"iff", w!"otherwise"] || isP p 59) ||
      cond1.head?.any (isW · w!"and") then none
  let mk (l : PTok) (c a : List PTok) : List PTok :=
    if isW l w!"iff" then pre ++ subj ++ [verb] ++ a ++ [l] ++ c ++ [period pos] else
    pre ++ [W pos w!"if"] ++ c ++ [comma pos, W pos w!"then"] ++ subj ++ [verb] ++ a ++ [period pos]
  some [mk link1 cond1 a1, mk link2 cond2 a2]

/-- `$n$ is even if and only if $n^2$ is.`: the words after the first `is` are those after the last. -/
def ellipsisForm (body : List PTok) : Option (List PTok) := do
  let l ← body.getLast?
  if !isWs l [w!"is", w!"are"] then none
  let i := body.findIdx fun p => isWs p [w!"is", w!"are"]
  let rest := body.drop (i + 1)
  let ws := rest.takeWhile fun p => match p.tok with | .word _ => !p.math && !isWs p [w!"if", w!"iff", w!"when", w!"whenever"] | _ => false
  let after := rest.drop ws.length
  if ws.isEmpty || ws.any (fun p => isWs p [w!"not", w!"and", w!"or", w!"only"]) || !after.head?.any (fun p => isWs p [w!"if", w!"iff", w!"when", w!"whenever"]) then none
  if (rest.filter fun p => isWs p [w!"is", w!"are"]).length != 1 then none
  some (body ++ ws ++ [period l.pos])

/-- `Fix a real $\gamma\in(0,1)$ and an integer $n\ge1$.` as `Let $\gamma\in(0,1)$ be a real number.`
and `Let $n\ge1$ be an integer.` -/
def fixForm (body : List PTok) : Option (List (List PTok)) := do
  let pos := (body.head?.map (·.pos)).getD 0
  let r ← afterLead [[w!"fix"], [w!"let", w!"us", w!"fix"], [w!"we", w!"fix"]] body
  let (rs, []) ← defRanges (r.length + 2) true [] (segs r) | none
  if rs.isEmpty then none
  rs.mapM fun r => do
    let ws ← plainOf r.words
    let head := [W pos w!"Let"] ++ r.math
    match ws with
    | [] => some (head ++ [period pos])
    | [a, n] =>
      if (a == w!"a" || a == w!"an") && n == w!"real" then some (head ++ [W pos w!"be"] ++ r.words ++ [W pos w!"number", period pos])
      else if a == w!"a" || a == w!"an" then some (head ++ [W pos w!"be"] ++ r.words ++ [period pos]) else none
    | a :: n => if (a == w!"a" || a == w!"an") && !n.any (fun w => (notInName ++ apposStops ++ [[44], w!"and", w!"or"]).contains w) then
        some (head ++ [W pos w!"be"] ++ r.words ++ [period pos]) else none

/-- `Given a finite group $G$ and $x\in G$, CLAIM` as `For every finite group $G$ and $x\in G$, CLAIM`. -/
def givenForm (body : List PTok) : Option (List PTok) := do
  let g ← body.head?
  if !isW g w!"given" then none
  let rest := body.drop 1
  let front := rest.takeWhile fun p => !isP p 44
  if front.length == rest.length || !front.any (·.tok == .mopen) || front.any (fun p => isWs p [w!"that", w!"some", w!"by", w!"in", w!"on"]) then none
  -- (an article after `given` or `and` starts a range)
  let rec every : Bool → List PTok → List PTok
    | _, [] => []
    | start, t :: ts =>
      if start && isWs t [w!"a", w!"an", w!"any", w!"every", w!"each"] then W t.pos w!"every" :: every false ts
      else t :: every (isW t w!"and") ts
  let front := match front with
    | t :: ts => if isWs t [w!"a", w!"an", w!"any", w!"every", w!"each"] then W t.pos w!"every" :: every false ts else every false front
    | [] => []
  some ([W g.pos w!"For"] ++ front ++ rest.drop front.length ++ [period g.pos])

/-- `Let $\gamma>0$ be real and let $n\ge1$ be an integer.`: one sentence for each `let`, with `a
real number` for `real`. -/
def letForm (body : List PTok) : Option (List (List PTok)) := do
  let l ← body.head?
  let pos := l.pos
  if !isW l w!"let" then none
  let rec split : List PTok → List PTok → List (List PTok)
    | cur, [] => [cur.reverse]
    | cur, t :: ts =>
      if isW t w!"let" && !cur.isEmpty then cur.reverse :: split [t] ts else split (t :: cur) ts
  let strip (ts : List PTok) : List PTok :=
    let ts := match ts.getLast? with | some a => if isW a w!"and" then dropLast ts else ts | none => ts
    match ts.getLast? with | some a => if isP a 44 then dropLast ts else ts | none => ts
  let parts := split [] body
  let parts := parts.zipIdx.map fun (p, i) => if i + 1 == parts.length then p else strip p
  let real (ts : List PTok) : List PTok := match ts.reverse with
    | r :: b :: before => if isW r w!"real" && isW b w!"be" then before.reverse ++ [b, W r.pos w!"a", r, W r.pos w!"number"] else ts
    | _ => ts
  -- (`Let $X$ be a compact space and $f\colon X\to\mathbb{R}$ continuous.`: the second object with
  -- its adjective, where the words before `and` are a noun phrase of the first)
  let second (ts : List PTok) : List (List PTok) := match segs ts with
    | [(false, l), (true, m), (false, ws), (true, m2), (false, adj)] =>
      (match plainOf ws, plainOf adj with
        | some ws', some [a] =>
          if l.length == 1 && ws'.head? == some w!"be" && ws'.getLast? == some w!"and" && ws'.length ≥ 3 && a.length > 1 &&
              !ws'.any (fun w => [w!"with", w!"of", w!"on", w!"in", w!"for", w!"such", w!"that", w!"between", [44]].contains w) &&
              !(notInName ++ apposStops).contains a then
            [l ++ m ++ dropLast ws, [W pos w!"let"] ++ m2 ++ [W pos w!"be"] ++ adj]
          else [ts]
        | _, _ => [ts])
    | _ => [ts]
  let out := (parts.flatMap second).map real
  if out == [body] then none else some (out.map (· ++ [period l.pos]))

/-- Nouns of a value: `the series $E(x)=\sum_{n=0}^\infty\frac{x^n}{n!}$`, `the number $f(x)=x^2+1$`. What is said of them for each `x` is said of the value. -/
def namedValues : List Codes :=
  [w!"number", w!"value", w!"sum", w!"series", w!"product", w!"quotient", w!"ratio", w!"difference", w!"integral", w!"limit", w!"expression", w!"quantity",
   w!"determinant", w!"supremum", w!"infimum", w!"maximum", w!"minimum", w!"norm"]

/-- Whether the words behind a formula say that it converges: `converges absolutely`, `diverges`, `is not convergent`. -/
def aboutConvergence (ts : List PTok) : Bool := match ts with
  | v :: r => isWs v [w!"converges", w!"diverges"] || (isW v w!"is" &&
      (r.dropWhile (isWs · [w!"not", w!"absolutely", w!"conditionally", w!"unconditionally", w!"uniformly", w!"also", w!"always"])).head?.any
        (isWs · [w!"convergent", w!"divergent", w!"summable"]))
  | [] => false

/-- The letters to which a sentence itself gives a value in front of what it says of them, each with its noun: `S` of `The series $S=\sum_n a_n$ converges to $2$.` -/
def valuedInFront (body : List PTok) : List (Codes × Codes) :=
  let ss := segs body
  (ss.zip (ss.drop 1)).filterMap fun (a, b) => do
    if a.1 || !b.1 then none
    let ws ← plainOf a.2
    let noun ← ws.getLast?
    if !(ws.reverse.take 5).contains w!"the" || noun == w!"the" then none
    let (_, x, _) ← openFormula b.2
    let (l, eq, _) ← splitTop isRelTok x
    if !(eq.tok == .msym 61 || eq.tok == .cmd w!"coloneqq") then none
    some ((← defHead l).key, noun)

/-- `The function $f\colon D\to\mathbb{R}$ given by $f(x)=e$ is convex.`, `The function $f(x)=e$ is …`:
the definition of `f`, and what the sentence says of it. `For every $x\in\mathbb{R}$, the series $E(x)=e$ converges.` says of the series `e` that it
converges, for each `x`, and `E(x)` names its sum; `the number $f(x)=e$ is positive` under such a range says it of `f(x)`. -/
def functionForm (avoid : List Codes) (body : List PTok) : Option (List (List PTok)) := do
  let pos := (body.head?.map (·.pos)).getD 0
  let (pre, b) := rangeFront body
  let (lead, m1, rest) ← match segs b with
    | (false, l) :: (true, m) :: rest => some (l, m, rest)
    | _ => none
  let ws ← plainOf lead
  if !(ws.head? == some w!"the" && defNoun ws) then none
  let verbs : List Codes := [w!"is", w!"has", w!"satisfies", w!"attains", w!"takes", w!"vanishes", w!"maps", w!"admits", w!"belongs", w!"converges", w!"diverges"]
  let isVerb (r : List (Bool × List PTok)) : Bool := match r with
    | (false, w :: _) :: _ => isWs w verbs
    | _ => false
  let dropComma (r : List (Bool × List PTok)) : List (Bool × List PTok) := match r with
    | (false, c :: ws) :: more => if isP c 44 then (if ws.isEmpty then more else (false, ws) :: more) else r
    | _ => r
  let isEq (m : List PTok) : Bool := match openFormula m with
    | some (_, x, _) => (match splitTop isRelTok x with
      | some (_, e, _) => e.tok == .msym 61 || e.tok == .cmd w!"coloneqq" | none => false)
    | none => false
  let (defn, eqn, more) ← match rest with
    | (false, g) :: (true, m2) :: more => do
      let g' ← some ((plainOf g).getD [w!"?"])
      if [[w!"given", w!"by"], [w!"defined", w!"by"], [[44], w!"given", w!"by"], [[44], w!"defined", w!"by"], [[44]]].contains g' && isEq m2 && isVerb (dropComma more) then
        some (lead ++ m1 ++ wordsAt pos [w!"defined", w!"by"] ++ m2, m2, dropComma more)
      else if isEq m1 && isVerb (dropComma rest) then some (lead ++ m1, m1, dropComma rest) else none
    | _ => if isEq m1 && isVerb (dropComma rest) then some (lead ++ m1, m1, dropComma rest) else none
  let noun := ws.getLast?.getD []
  let verb : List PTok := match more with | (false, vs) :: _ => vs | _ => []
  let (_, equation, _) ← openFormula eqn
  let (left, _, value) ← splitTop isRelTok equation
  let consider (range : List PTok) : Option (List PTok) := defForm avoid (pre ++ [W pos w!"consider"] ++ defn ++ range ++ [period pos])
  if namedValues.contains noun then
    let letters := ((defHead left).map fun h => h.args ++ (lettersOf h.sub).getD []).getD []
    let ranged (ts : List PTok) : Bool := ts.any fun p => p.math && letters.contains p.tok
    -- (`converges for every $x\in(-1,1)$`: a range that stands behind is the domain of the name)
    let behind ← match segs ((unsegs more).dropWhile (!isW · w!"for")) with
      | (false, q) :: (true, m) :: after =>
        if !(ranged m && (aboutConvergence verb || q.any (isWs · [w!"every", w!"all", w!"each", w!"any"]))) then some [] else
        if (match after with | [] => true | (false, c :: _) :: _ => isP c 44 | _ => false) then some (q ++ m) else none
      | _ => some []
    if aboutConvergence verb then
      -- (a range in the formula, `$E(x)=e,\ x\in D$`, is about the definition alone)
      if hasTopRel value || (splitTop (· == .msym 44) value).isSome then none
      return [← consider behind, pre ++ lead ++ formulaOf pos value ++ unsegs more ++ [period pos]]
    if verb.head?.any (isWs · [w!"is", w!"belongs"]) && (ranged pre || !behind.isEmpty) then
      return [← consider behind, pre ++ formulaOf pos left ++ unsegs more ++ [period pos]]
  let first ← consider []
  let (_, n, _) ← openFormula m1
  let isStop (t : Tok) : Bool := t == .msym 58 || t == .cmd w!"colon" || isRelTok t
  let h ← defHead (match splitTop isStop n with | some (f, _, _) => f | none => n)
  some [first, pre ++ formulaOf pos h.name ++ unsegs more ++ [period pos]]

/-- `The function $h(x)=x^2$ is convex.`, `If $a>0$, then the map $h(x)=ax^2$ is convex.`: the name of the function that a statement writes with its values, the
sentence that defines it, and whether the statement has the name once more (`…, and $h(2)=4$`). -/
def namedInPassing (avoid : List Codes) (body : List PTok) : Option (PTok × List PTok × Bool) := do
  let ss := segs body
  let two (ws : List PTok) : List PTok := ws.drop (ws.length - 2)
  let i := (ss.zip (ss.drop 1)).findIdx fun (a, m) => !a.1 && m.1 && (plainOf (two a.2)).any [[w!"the", w!"function"], [w!"the", w!"map"]].contains
  let (_, ws) ← ss[i]?
  let (_, m) ← ss[i + 1]?
  let (_, x, _) ← openFormula m
  let (l, eq, e) ← splitTop isRelTok x
  let h ← defHead l
  let [t] := h.name | none
  if h.args.isEmpty || !(eq.tok == .msym 61 || eq.tok == .cmd w!"coloneqq") || hasTopRel e then none
  -- (the range in front of the function, `For every $a>0$, the function $h(x)=ax^2$ …`, is that of its definition)
  let (pre, b) := rangeFront body
  let front := if (segs b).head?.any (fun s => !s.1 && s.2.length == 2) then pre else []
  let d ← defForm avoid (front ++ [W t.pos w!"consider"] ++ two ws ++ m ++ [period t.pos])
  some (t, d, ss.zipIdx.any fun (s, j) => s.1 && j != i + 1 && s.2.any (·.tok == t.tok))

/-- `The sequence $a_n=1/n$ converges to $0$ as $n\to\infty$.` as `We have $\lim_{n\to\infty}(1/n)=0$.` -/
def limitForm (body : List PTok) : Option (List PTok) := do
  let pos := (body.head?.map (·.pos)).getD 0
  let (pre, b) := binderFront body
  -- (the reader writes `The sequence $a$ converges to` as `$a$ is converging to`)
  let (l, m1, ws, m2, rest) ← match segs b with
    | (false, l) :: (true, m1) :: (false, ws) :: (true, m2) :: rest => some (l, m1, ws, m2, rest)
    | (true, m1) :: (false, ws) :: (true, m2) :: rest => some ([], m1, ws, m2, rest)
    | _ => none
  if !(l.isEmpty || (← plainOf l) == [w!"the", w!"sequence"]) then none
  if ![[w!"converges", w!"to"], [w!"tends", w!"to"], [w!"is", w!"converging", w!"to"], [w!"is", w!"tending", w!"to"]].contains (← plainOf ws) then none
  let (_, x, _) ← openFormula m1
  let (_, lim, _) ← openFormula m2
  let (a, eq, e) ← splitTop isRelTok x
  let h ← defHead a
  let n ← match h.sub with | [n] => (match n.tok with | .mvar _ => some n | _ => none) | _ => none
  if !h.args.isEmpty || hasTopRel e || hasTopRel lim || !(eq.tok == .msym 61 || eq.tok == .cmd w!"coloneqq") || lim.any (·.tok == .cmd w!"infty") then none
  let t (k : Tok) : PTok := ⟨k, pos, true⟩
  let toInf : List Tok := [n.tok, .cmd w!"to", .cmd w!"infty"]
  let ok := match rest with
    | [] => true
    | [(false, as_), (true, r)] => plainOf as_ == some [w!"as"] && (inner r).map (·.tok) == toInf
    | _ => false
  if !ok then none
  some (pre ++ wordsAt pos [w!"we", w!"have"] ++ formulaOf pos ([t (.cmd w!"lim"), t (.msym 95), t .lbrace] ++ toInf.map t ++ [t .rbrace, t (.msym 40)] ++ e ++
    [t (.msym 41), t (.msym 61)] ++ lim) ++ [period pos])

/-- `There exist irrational numbers $a$ and $b$ such that …` as `There exist an irrational number $a$
and an irrational number $b$ such that …`. -/
def existForm (body : List PTok) : Option (List PTok) := do
  let pos := (body.head?.map (·.pos)).getD 0
  let (pre, b) := binderFront body
  let (l, m1, a, m2, ws, rest) ← match segs b with
    | (false, l) :: (true, m1) :: (false, a) :: (true, m2) :: (false, ws) :: rest => some (l, m1, a, m2, ws, rest)
    | _ => none
  let ws' ← plainOf (ws.take 2)
  if ws' != [w!"such", w!"that"] || (← plainOf a) != [w!"and"] then none
  if (inner m1).length != 1 || (inner m2).length != 1 then none
  let np ← afterAny [[w!"there", w!"exist"], [w!"there", w!"are"]] (← plainOf l)
  let last ← np.getLast?
  let one ← if last == w!"numbers" then some w!"number" else if last == w!"integers" then some w!"integer" else none
  if np.length > 3 || np.any (fun w => (notInName ++ apposStops ++ [w!"two", w!"distinct", w!"different", w!"no", [44], w!"infinitely", w!"many", w!"coprime", w!"consecutive"]).contains w) then none
  let np := dropLast np ++ [one]
  let art : Codes := match np.head? >>= List.head? with
    | some c => if [97, 101, 105, 111, 117].contains c then w!"an" else w!"a"
    | none => w!"a"
  some (pre ++ wordsAt pos ([w!"there", w!"exist", art] ++ np) ++ m1 ++ wordsAt pos ([w!"and", art] ++ np) ++ m2 ++ ws ++ unsegs rest ++ [period pos])

/-- `$φ$, with strict inequality if A` (`and the inequality is strict if A`), for `φ` one relation
`L ≤ R` or `L ≥ R`: `We have $φ$.` and `If A, then $L<R$.`; for `if and only if A`, `We have $L<R$
if and only if A.` A statement behind it (`if $x\ne0$, and $x^4\ge0$`) is no part of `A`: `We have $L<R$ if A, and …`. What else stands
behind it is read by `Natural.equalityCases`. -/
def strictForm (body : List PTok) : Option (List (List PTok)) := do
  let pos := (body.head?.map (·.pos)).getD 0
  let (pre, b) := binderFront body
  let (lead, m, ws, rest) ← match segs b with
    | (false, l) :: (true, m) :: (false, ws) :: rest => some (l, m, ws, rest)
    | (true, m) :: (false, ws) :: rest => some ([], m, ws, rest)
    | _ => none
  if !(lead.isEmpty || plainOf lead == some [w!"we", w!"have"]) then none
  let ws ← plainOf ws
  let r ← afterAny [[[44], w!"with", w!"strict", w!"inequality"], [w!"with", w!"strict", w!"inequality"],
    [[44], w!"and", w!"the", w!"inequality", w!"is", w!"strict"], [w!"and", w!"the", w!"inequality", w!"is", w!"strict"],
    [[44], w!"where", w!"the", w!"inequality", w!"is", w!"strict"]] ws
  let (iff, r) ← match afterAny [[w!"if", w!"and", w!"only", w!"if"]] r with
    | some r => some (true, r)
    | none => (afterAny [[w!"if"], [w!"when"], [w!"whenever"]] r).map (false, ·)
  let cond := wordsAt pos r ++ unsegs rest
  if cond.isEmpty || cond.any (fun p => isWs p [w!"if", w!"iff", w!"only", w!"then", w!"or", w!"equality", w!"provided", w!"unless", w!"assuming", w!"given", w!"when",
      w!"whenever", w!"once", w!"case", w!"long"] || isP p 59) then none
  let more : Bool := (cond.zip (cond.drop 1)).any fun (p, q) => isP p 44 && isWs q [w!"and", w!"but", w!"so", w!"hence", w!"thus", w!"therefore", w!"while", w!"whereas"]
  let (o, x, _) ← openFormula m
  if o.any (·.tok == .cmd w!"text") then none
  let (l, rel, rr) ← splitTop isRelTok x
  if hasTopRel rr || l.isEmpty || rr.isEmpty then none
  let strict ← if [w!"le", w!"leq", w!"leqslant"].any (rel.tok == .cmd ·) then some 60
    else if [w!"ge", w!"geq", w!"geqslant"].any (rel.tok == .cmd ·) then some 62 else none
  let s := formulaOf pos (l ++ [⟨.msym strict, pos, true⟩] ++ rr)
  let have_ := wordsAt pos [w!"we", w!"have"]
  some [pre ++ have_ ++ formulaOf pos x ++ [period pos],
    pre ++ (if iff then have_ ++ s ++ wordsAt pos [w!"if", w!"and", w!"only", w!"if"] ++ cond
      else if more then have_ ++ s ++ [W pos w!"if"] ++ cond
      else [W pos w!"if"] ++ cond ++ wordsAt pos [[44], w!"then"] ++ s) ++ [period pos]]

/-- `For every real number $x$, the following are equivalent: …`, `The following are equivalent for a
real number $x$: …`: `Let $x$ be a real number.` and `The following are equivalent: …` -/
def equivForm (body : List PTok) : Option (List (List PTok)) := do
  let pos := (body.head?.map (·.pos)).getD 0
  let (first, list) := body.span fun p => !isP p 58
  if list.isEmpty then none
  let isEquiv (ts : List PTok) : Bool := Segment.equivWords ts.reverse && ts.length ≤ 7 && ts.head?.any (isW · w!"the")
  let (range, words) ← match first with
    | f :: r =>
      if isW f w!"for" then
        let i := r.findIdx fun p => isP p 44
        if isEquiv (r.drop (i + 1)) then some (r.take i, r.drop (i + 1)) else none
      else
        let i := first.findIdx fun p => isW p w!"for"
        if isEquiv (first.take i) then some (first.drop (i + 1), first.take i) else none
    | [] => none
  -- (each range as an object to fix: `every real number $x$` is `a real number $x$`)
  let vowel (p : PTok) : Bool := match p.tok with | .word (c :: _) => [97, 101, 105, 111].contains (Lex.lower c) | _ => false
  let rec objects : Bool → List PTok → List PTok
    | _, [] => []
    | start, t :: ts =>
      if start && isWs t [w!"every", w!"each", w!"any"] then
        (if ts.head?.any vowel then W t.pos w!"an" else W t.pos w!"a") :: objects false ts
      else t :: objects (isW t w!"and") ts
  let fixed ← fixForm (W pos w!"fix" :: objects true range)
  some (fixed ++ [words ++ list ++ [period pos]])

/-- `If A, then B; if C, then D.` (`, while if C`, `, whereas if C`, `, but if C`): one sentence for
each `if`, each with the binders at the start of the sentence. Not `, and if C`: there A may still
hold. -/
def ifsForm (body : List PTok) : Option (List (List PTok)) := do
  let pos := (body.head?.map (·.pos)).getD 0
  let (pre, b) := binderFront body
  let f ← b.head?
  if !isW f w!"if" || b.any (fun p => isWs p [w!"otherwise", w!"moreover", w!"further", w!"furthermore", w!"also", w!"addition", w!"additionally"]) then none
  let rec split : List PTok → List PTok → List (List PTok)
    | cur, [] => [cur.reverse]
    | cur, t :: ts =>
      if !(isP t 44 || isP t 59) then split (t :: cur) ts else
      match ts with
      | a :: c :: _ =>
        if isW a w!"if" && isP t 59 then cur.reverse :: split [] ts
        else if isWs a [w!"while", w!"whereas", w!"but"] && isW c w!"if" then cur.reverse :: split [] ts
        else split (t :: cur) ts
      | _ => split (t :: cur) ts
  let parts := (split [] b).map fun p => match p with
    | a :: r => if isWs a [w!"while", w!"whereas", w!"but"] then r else p
    | [] => p
  if parts.length < 2 then none
  -- (each part is `if A, [then] B`)
  if parts.any (fun p => !p.head?.any (isW · w!"if") || !p.any (fun q => isP q 44 || isW q w!"then") ||
      (p.filter (isW · w!"if")).length != 1) then none
  some (parts.map fun p => pre ++ p ++ [period pos])

/-- `real-valued function $f$ on $D$`: `Let $f$ be a continuous real-valued function on $D$.` as `Let
$f\colon D\to\mathbb{R}$ be a continuous function.` (`complex-valued`: `\mathbb{C}`). -/
def valuedForm (body : List PTok) : Option (List PTok) := do
  let l ← body.head?
  if !isW l w!"let" then none
  let (m, ws, d, tail) ← match segs body with
    | [(false, [_]), (true, m), (false, ws), (true, d)] => some (m, ws, d, [])
    | (false, [_]) :: (true, m) :: (false, ws) :: (true, d) :: (false, t) :: more =>
      if t.head?.any (fun p => isWs p [w!"with", w!"such"]) then some (m, ws, d, t ++ unsegs more) else none
    | _ => none
  let (_, f, _) ← openFormula m
  let [f] := f | none
  let (_, d, _) ← openFormula d
  if hasTopRel d || d.isEmpty then none
  let ws ← plainOf ws
  let (w, ws') ← match ws with | w :: r => some (w, r) | [] => none
  let i := ws'.findIdx fun x => x == w!"valued"
  if w != w!"be" || i < 3 || ws'.drop i != [w!"valued", w!"function", w!"on"] || ws'[i - 1]? != some [45] then none
  let field ← match ws'[i - 2]? with
    | some k => if k == w!"real" then some 82 else if k == w!"complex" then some 67 else none
    | none => none
  let adjs := ws'.take (i - 2)
  if !(adjs.head? == some w!"a" || adjs.head? == some w!"an") || adjs.length > 5 then none
  let pos := l.pos
  let t (k : Tok) : PTok := ⟨k, pos, true⟩
  some ([l] ++ formulaOf pos ([f, t (.msym 58)] ++ d ++ [t (.cmd w!"to"), t (.cmd w!"mathbb"), t .lbrace, t (.mvar field), t .rbrace]) ++
    wordsAt pos ([w!"be"] ++ adjs ++ [w!"function"]) ++ tail ++ [period pos])

/-- Phrases of a statement in the words that the grammar reads: `exactly when` is `if and only if`
(after `equality holds`, the other way round), `Then we also have` is `Then we have`, `any two real
numbers` is `all real numbers`, `, where equality holds if` is `, with equality if`, `there exists a
real number $c$ satisfying $φ$` is `there exists a real number $c$ such that $φ$`, `The series …
does not converge` is `The series … diverges`. -/
def phraseForm (body : List PTok) : Option (List PTok) :=
  let there := body.any (isW · w!"there")
  let series := match body with | a :: b :: _ => isW a w!"the" && isW b w!"series" | _ => false
  -- (`Equality holds if and only if $φ$.`, a sentence of its own)
  let equality := match body with
    | a :: b :: _ => (isW a w!"equality" || (isWs a [w!"moreover", w!"furthermore", w!"here", w!"also", w!"and"])) &&
        (isW a w!"equality" || isW b w!"equality" || isP b 44) &&
        (body.take 4).any (isW · w!"equality") && (body.take 5).any (isWs · [w!"holds", w!"occurs"])
    | _ => false
  let iff (pos : Nat) : List PTok := wordsAt pos [w!"if", w!"and", w!"only", w!"if"]
  let rec go : Nat → Option PTok → List PTok → List PTok
    | 0, _, ts => ts
    | _ + 1, _, [] => []
    | f + 1, prev, t :: ts =>
      let skip (l : List Codes) (n : Nat) (out : List PTok) : Option (List PTok) :=
        match plainOf ((t :: ts).take l.length) with
        | some ws => if ws == l && (t :: ts).length ≥ l.length then
            some (out ++ go f out.getLast? ((t :: ts).drop (l.length + n))) else none
        | none => none
      let p := t.pos
      let afterWord (ws : List Codes) : Bool := prev.any (isWs · ws)
      let afterMath : Bool := prev.any (·.tok == .mclose)
      -- (`satisfying $x>0$ or $B$ is empty`: a clause in words is no object of the word, as it is none of `with`)
      let next : List PTok := (ts.dropWhile (·.tok != .mclose)).drop 1
      let goesOn : Bool := next.head?.any (isWs · [w!"and", w!"or"]) || (next.head?.any (isP · 44) && (next.drop 1).head?.any (isW · w!"or"))
      let first : List (Option (List PTok)) :=
        (if equality then
          [skip [w!"holds", w!"if", w!"and", w!"only", w!"if"] 0 (wordsAt p [w!"holds", w!"exactly", w!"when"]),
           skip [w!"occurs", w!"if", w!"and", w!"only", w!"if"] 0 (wordsAt p [w!"holds", w!"exactly", w!"when"]),
           skip [w!"holds", w!"precisely", w!"when"] 0 (wordsAt p [w!"holds", w!"exactly", w!"when"])]
        else
          [skip [w!"exactly", w!"when"] 0 (iff p), skip [w!"precisely", w!"when"] 0 (iff p),
           skip [w!"exactly", w!"if"] 0 (iff p), skip [w!"precisely", w!"if"] 0 (iff p),
           skip [w!"where", w!"equality", w!"holds"] 0 (wordsAt p [w!"with", w!"equality"]),
           skip [w!"and", w!"we", w!"have", w!"equality"] 0 (wordsAt p [w!"with", w!"equality"]),
           skip [w!"where", w!"equality", w!"occurs"] 0 (wordsAt p [w!"with", w!"equality"])]) ++
        [if afterWord [w!"for"] || prev.isNone then skip [w!"any", w!"two"] 0 [W p w!"all"] else none,
         if there && afterMath && ts.head?.any (·.tok == .mopen) then
           skip [w!"satisfying"] 0 (wordsAt p (if goesOn then [w!"with"] else [w!"such", w!"that"])) else none,
         if series then skip [w!"does", w!"not", w!"converge"] 0 [W p w!"diverges"] else none,
         skip [w!"we", w!"also", w!"have"] 0 (wordsAt p [w!"we", w!"have"]),
         skip [w!"we", w!"then", w!"have"] 0 (wordsAt p [w!"we", w!"have"]),
         skip [w!"we", w!"therefore", w!"have"] 0 (wordsAt p [w!"we", w!"have"]),
         skip [w!"then", w!"necessarily"] 0 [W p w!"then"], skip [w!"then", w!"clearly"] 0 [W p w!"then"]]
      match first.findSome? id with
      | some out => out
      | none => t :: go f (some t) ts
  let out := go (body.length + 1) none body
  if out == body then none else some out

/-- The parts of a sentence between the words that join statements, each with whether a comma or a semicolon stands before it. -/
def joinedParts : Bool → List PTok → List PTok → List (Bool × List PTok)
  | c, cur, [] => [(c, cur.reverse)]
  | c, cur, p :: rest =>
    if isP p 59 then (c, cur.reverse) :: joinedParts true [] rest
    else if isWs p [w!"and", w!"but", w!"or", w!"so", w!"hence", w!"thus", w!"therefore", w!"while", w!"whereas"] then
      (c, cur.reverse) :: joinedParts (cur.head?.any (isP · 44)) [] rest
    else joinedParts c (p :: cur) rest

/-- `Any two real numbers $x$ and $y$ satisfy $φ$.` as `For all real numbers $x$ and $y$, we have $φ$.` -/
def satisfyForm (body : List PTok) : Option (List PTok) := do
  let pos := (body.head?.map (·.pos)).getD 0
  let r ← afterLead [[w!"any", w!"two"], [w!"all"]] body
  let i := r.findIdx (isW · w!"satisfy")
  let v ← r[i]?
  let objs := r.take i
  let after := r.drop (i + 1)
  if !after.head?.any (fun p => match p.tok with | .mopen | .begin _ => true | _ => false) then none
  if (segs objs).any (fun x => !x.1 && x.2.any fun p => isWs p [w!"with", w!"such", w!"that", w!"of", w!"in", w!"on"]) then none
  -- (`All real numbers $x$ satisfy $x>a$ if and only if $a<0$.`: the second side is about no `x`, and so the phrase belongs to the first)
  -- (the letters of the phrase are those in front of the relation, `x` of `all $x\in A$`)
  let letters (q : List PTok) : List Codes := q.filterMap fun p => match p.tok with | .mvar c => some [c] | .cmd n => if Grammar.isLetterName n then some (Math.cmdKey n) else none | _ => none
  let ls := (segs objs).flatMap fun x => if !x.1 then [] else
    let own := letters (x.2.takeWhile (!isRelTok ·.tok))
    if own.isEmpty then letters x.2 else own
  let link := after.dropWhile fun p => !isWs p [w!"iff", w!"only", w!"precisely", w!"exactly", w!"implies", w!"imply"]
  let about (q : List PTok) : Bool := (letters q).any ls.contains
  if !link.isEmpty && !about link then none
  -- (`All real numbers $x$ satisfy $x^2\ge0$, and $B$ is not empty.`: nor is the statement after `and`. So of every further statement, but for the
  -- formulas of `satisfy $x>0$ and $x<a$ and $a>1$`, the objects of the verb)
  let quantifies (q : List PTok) : Bool := q.any (isWs · [w!"there", w!"every", w!"each", w!"some", w!"no", w!"all", w!"any"])
  let formula (q : List PTok) : Bool := match segs q with | [x] => x.1 | _ => false
  if ((joinedParts false [] after).drop 1).any fun (apart, q) => (!about q || quantifies q) && (apart || !formula q) then none
  some (wordsAt pos [w!"for", w!"all"] ++ objs ++ [comma v.pos] ++ wordsAt v.pos [w!"we", w!"have"] ++ after ++ [period pos])

/-- The other wordings of a sentence that introduces objects, in a result or in the running text. -/
def hypothesisForms (body : List PTok) : List (List (List PTok)) :=
  (fixForm body).toList ++ (letForm body).toList ++ ((valuedForm body).map ([·])).toList

/-- `If A, then B`: the condition in front of a statement, and the statement. -/
def ifFront (ts : List PTok) : Option (List PTok × List PTok) := do
  let (pre, b) := binderFront ts
  let f ← b.head?
  if !isW f w!"if" then none
  let a := b.takeWhile fun p => !isP p 44
  if a.length == b.length then none
  let r := b.drop (a.length + 1)
  let t ← r.head?
  if !isW t w!"then" then none
  some (pre ++ a ++ [comma t.pos, t], r.drop 1)

/-- The other wordings of a statement. After a phrase that says nothing (`In fact,`), also the
rest of the sentence as it is. -/
def statementForms (avoid : List Codes) (toks : List PTok) : List (List (List PTok)) :=
  let body0 := sentenceBody toks
  let led := afterLead statementLeads body0
  let body := led.getD body0
  let one (o : Option (List PTok)) : List (List (List PTok)) := (o.map ([·])).toList
  -- (`If $a>0$, then the equation $x^2=a$ has a solution`: the letters of the condition are no unknowns)
  let after (front : List PTok) : List Codes := avoid ++ front.filterMap fun p => match p.tok with | .mvar c => some [c] | .cmd n => if Grammar.isLetterName n then some (Math.cmdKey n) else none | _ => none
  -- (the forms of a statement that may stand after `If A, then`)
  let inner (avoid : List Codes) (b : List PTok) : List (List (List PTok)) :=
    -- (`$2^a+x^2$ has no real zeros when A and … when B`: each part in the words of `solutionForm`)
    let cases := (casesForm b).toList
    let solved := cases.filterMap fun ss => ss.mapM fun s => do
      let (front, r) ← ifFront (sentenceBody s)
      (solutionForm (after front) r).map (front ++ ·)
    one (solutionForm avoid b) ++ cases ++ solved ++ (strictForm b).toList ++ one (ellipsisForm b)
  let forms (b : List PTok) : List (List (List PTok)) :=
    inner avoid b ++
    (match ifFront b with
      | some (front, r) => (inner (after front) r).map (·.map (front ++ ·))
      | none => []) ++
    (equivForm b).toList ++ (ifsForm b).toList ++ (hypothesisForms b) ++
    one (satisfyForm b) ++ one (givenForm b) ++ (functionForm avoid b).toList ++ one (limitForm b) ++ one (existForm b)
  let pos := (toks.head?.map (·.pos)).getD 0
  (if led.isSome then [[body ++ [period pos]]] else []) ++ forms body ++
  (match phraseForm body with
    | some b => [[b ++ [period pos]]] ++ forms b
    | none => []) ++
  -- (`Then any two real numbers $x$ and $y$ satisfy …`: the first word says nothing)
  (match body with
    | t :: r => if isW t w!"then" then forms r else []
    | [] => [])

end Flex

end Leanify
