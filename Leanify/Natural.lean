import Leanify.Wording

/-!
# Natural wordings

One statement has many wordings, and the grammar reads the standard ones. This module turns a
sentence without a reading into sentences with the same meaning, one small step at a time, until
the grammar reads each of them:

    If $n$ is odd, then so is $n^2$, and hence $n^2+1$ is even.
    If $n$ is odd, then so is $n^2$.          If $n$ is odd, then $n^2+1$ is even.
    If $n$ is odd, then $n^2$ is odd.

A step is a rule for every article, and each has these properties:

* It says the same as the sentence. Where a wording has two meanings, there is no step.
* It works on the whole sentence, from its first token to its last one, so nothing that the
  author wrote is lost.
* It moves words and formulas and does not change a formula. (Exceptions are named: an
  inequality with a case of equality gives the equation of its two sides.)

The steps come after every other reading of a sentence, so a sentence that is read without them
keeps its reading. What a step gives is read like any other sentence, with the same refusals.
-/

namespace Leanify

/-- The words of a phrase, each as `w!` writes it. A comma is a word of its own. -/
syntax:max "ph!" str : term

open Lean Elab Term Meta in
elab_rules : term
  | `(ph! $s:str) => do
    let ws := (s.getString.splitOn " ").filter (· != "")
    let ls ← ws.mapM fun w => mkListLit (mkConst ``Nat) (w.toList.map fun c => mkRawNatLit c.toNat)
    mkListLit (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)) ls

namespace Natural

open Flex

/-! ### The pieces of a sentence -/

/-- A piece of a sentence: a word (in lower case, with its token), a formula, or another token. -/
inductive Item where
  | wd (word : Codes) (tok : PTok)
  | mt (toks : List PTok)
  | ot (tok : PTok)
  deriving DecidableEq, Inhabited

namespace Item

/-- What a phrase compares: the word, `[0]` for a formula, the character of a punctuation mark. -/
def key : Item → Codes
  | .wd w _ => w
  | .mt _ => [0]
  | .ot p => match p.tok with | .punct c => [c] | _ => [1]

def pos : Item → Nat
  | .wd _ p => p.pos
  | .mt ts => (ts.head?.map (·.pos)).getD 0
  | .ot p => p.pos

def isM : Item → Bool | .mt _ => true | _ => false
def isIn (i : Item) (ws : List Codes) : Bool := ws.contains i.key

end Item

abbrev Items := List Item

def items (ts : List PTok) : Items := (segs ts).flatMap fun s =>
  if s.1 then [.mt s.2] else s.2.map fun p => match p.tok with
    | .word w => if p.math then .ot p else .wd (Grammar.lower w) p
    | _ => .ot p

def flat (is : Items) : List PTok := is.flatMap fun i => match i with
  | .wd _ p => [p]
  | .mt ts => ts
  | .ot p => [p]

def posOf (is : Items) : Nat := (is.head?.map (·.pos)).getD 0

/-- The words `ws` as pieces of a sentence. -/
def say (pos : Nat) (ws : List Codes) : Items := ws.map fun w => match w with
  | [c] => if [44, 45, 58, 59].contains c then .ot ⟨.punct c, pos, false⟩ else .wd w (W pos w)
  | _ => .wd w (W pos w)

def starts (p : List Codes) (is : Items) : Bool := (is.take p.length).map (·.key) == p

/-- What follows the first of the phrases that the pieces start with. -/
def after (ps : List (List Codes)) (is : Items) : Option Items :=
  (ps.find? (starts · is)).map fun p => is.drop p.length

/-- The first place with one of the phrases: what is before it, the phrase, what is after it. -/
def cut (ps : List (List Codes)) : Items → Option (Items × List Codes × Items)
  | [] => none
  | i :: rest => match ps.find? (starts · (i :: rest)) with
    | some p => some ([], p, (i :: rest).drop p.length)
    | none => (cut ps rest).map fun (a, p, b) => (i :: a, p, b)

/-- The last place with one of the phrases. -/
def cutLast (ps : List (List Codes)) : Items → Option (Items × List Codes × Items)
  | [] => none
  | i :: rest => match cutLast ps rest with
    | some (a, p, b) => some (i :: a, p, b)
    | none => (ps.find? (starts · (i :: rest))).map fun p => ([], p, (i :: rest).drop p.length)

def has (ws : List Codes) (is : Items) : Bool := is.any (·.isIn ws)

def dropComma (is : Items) : Items := match is with
  | i :: r => if i.key == [44] then r else is
  | [] => []

def dropCommaEnd (is : Items) : Items := match is.getLast? with
  | some i => if i.key == [44] || i.key == [59] then is.dropLast else is
  | none => []

/-! ### Formulas -/

/-- The tokens of a formula of one row, without its delimiters and its last punctuation. -/
def bodyOf (ts : List PTok) : List PTok := match openFormula ts with
  | some (_, b, _) => b
  | none => []

/-- Whether a command is a letter: a Greek one, or a name with a mark (`x'`, `x^*`), with an index (`x_0`, `Math.isOwnName`) or in a font
(`Math.isFontName`). -/
def isLetterCmd (n : Codes) : Bool := Math.greekNames.contains n || Math.isMarked n || Math.isOwnName n || Math.isFontName n

/-- The letter at the head of the tokens, also one in a font (`\mathbf{x}`): its name, and what follows it. -/
def letterAt (ts : List PTok) : Option (Codes × List PTok) := match ts with
  | [] => none
  | t :: r => match t.tok with
    | .mvar c => some ([c], r)
    | .cmd n => if isLetterCmd n then some (Math.cmdKey n, r) else Math.fontLetter ts
    | _ => none

/-- The letters of a formula. `\mathbb{R}` and `\mathrm{Var}` are none of them. -/
def lettersGo : Nat → List PTok → List Codes
  | 0, _ => []
  | _, [] => []
  | f + 1, t :: rest => match t.tok with
    | .mvar c => [c] :: lettersGo f rest
    | .cmd n =>
      if Math.wFonts.contains n || n == w!"text" then (match Math.fontLetter (t :: rest) with
        | some (k, r) => k :: lettersGo f r
        | none => match takeGroup rest with | some (_, r) => lettersGo f r | none => [])
      -- (the letter of a family in `\gamma_T` is not the `\gamma` of `every $\gamma\in\Gamma$`)
      else if isLetterCmd n then (if n.take 2 == [64, 59] then n else Math.cmdKey n) :: lettersGo f rest else lettersGo f rest
    | _ => lettersGo f rest

def letters (ts : List PTok) : List Codes := (lettersGo (ts.length + 1) (inner ts)).eraseDups

def lettersIn (is : Items) : List Codes := (is.flatMap fun i => match i with | .mt ts => letters ts | _ => []).eraseDups

/-- The names in a formula: its letters, each with its accent and its subscript. `x_0` and `\tilde x` are other names than `x`; the letters in a subscript are names
too (`n` in `a_n`). -/
def namesGo : Nat → List PTok → List (Codes × List Tok)
  | 0, _ | _, [] => []
  | f + 1, t :: rest =>
    let bare (g : List PTok) : List PTok := g.filter fun u => u.tok != .lbrace && u.tok != .rbrace
    let named (v : Codes) (nm : List Tok) (r : List PTok) : List (Codes × List Tok) := match r with
      | u :: r' => if u.tok != .msym 95 then (v, nm) :: namesGo f r else match takeGroup r' with
        | some (g, r'') => (v, nm ++ (bare g).map (·.tok)) :: (namesGo f g ++ namesGo f r'')
        | none => [(v, nm)]
      | [] => [(v, nm)]
    match letterAt (t :: rest), t.tok with
    | some (v, r), _ => named v [t.tok] r
    | none, .cmd n =>
      let accents : List Codes := [w!"tilde", w!"widetilde", w!"hat", w!"widehat", w!"bar", w!"overline", w!"underline", w!"dot", w!"ddot", w!"check", w!"breve", w!"vec"]
      match takeGroup rest with
      | some (g, r) =>
        if Math.wFonts.contains n || n == w!"text" then namesGo f r else
        if !accents.contains n then namesGo f rest else match letterAt (bare g) with
          | some (v, []) => named v [t.tok, .cmd v] r
          | _ => namesGo f g ++ namesGo f r
      | none => namesGo f rest
    | none, _ => namesGo f rest

def namesOf (ts : List PTok) : List (Codes × List Tok) := namesGo (ts.length + 1) (inner ts)

/-- A name as the letters of the text are written, `x_0`; nothing for one with an accent or a longer subscript. -/
def nameKey (n : Codes × List Tok) : Codes := match n.2.drop 1 with
  | [] => n.1
  | [.mnum k] => n.1 ++ [95] ++ (Nat.toDigits 10 k).map Char.toNat
  | [.mvar c] => n.1 ++ [95, c]
  | _ => []

/-- The letter that a formula consists of. -/
def single (ts : List PTok) : Option Codes := match letterAt (bodyOf ts) with
  | some (k, []) => some k
  | _ => none

/-- The letters of `$a,b,c$`. -/
def singles (ts : List PTok) : Option (List Codes) :=
  let b := bodyOf ts
  let rec go : Nat → List PTok → Option (List Codes)
    | 0, _ => none
    | f + 1, b => do
      let (k, rest) ← letterAt b
      match rest with
      | [] => some [k]
      | c :: rest' => if c.tok == .msym 44 then (go f rest').map (k :: ·) else none
  go (b.length + 1) b

/-- `f\colon A\to B`: the name of the map. -/
def mapName (ts : List PTok) : Option (List PTok) := do
  let b := bodyOf ts
  let (f, _, sig) ← splitTop (fun t => t == .msym 58 || t == .cmd w!"colon") b
  if !(withTop 0 sig).any (fun (t, top) => top && [Tok.cmd w!"to", .cmd w!"rightarrow", .cmd w!"longrightarrow"].contains t.tok) then none
  let _ ← defHead f
  some f

/-- The letters that a sentence introduces with `let` or a word like it, `x` and `h` in `Let $x$ be a real number and let $h\ne0$.`, and those that it
gives a signature, `f` in `If $f\colon A\to B$ is injective, …`. -/
def letLetters (is : Items) : List Codes :=
  -- (the left side of the first relation or of the colon, where it is a list of letters)
  let subjects (ts : List PTok) : List Codes :=
    (singles (formulaOf 0 ((bodyOf ts).takeWhile fun t => !(isRelTok t.tok || t.tok == .msym 58 || t.tok == .cmd w!"colon")))).getD []
  -- (`on`: the next formula is an object of the verb, `let $x$, $y$ and $z\ne0$`)
  let rec go : Bool → Items → List Codes
    | _, [] => []
    | on, .mt ts :: r => (match mapName ts with | some f => letters f | none => if on then subjects ts else []) ++ go on r
    | on, i :: r => go (i.isIn [w!"let", w!"fix", w!"consider", w!"choose", w!"take", w!"pick"] || (on && i.isIn [[44], w!"and"])) r
  go false is

/-- The letters of which a sentence says anew what they are, whatever it says of them: those of `letLetters`, and `x` in `$x$ denotes …`, `we denote by $x$ …`,
`…, denoted by $x$` and `we write $x$ for …`. -/
def namedAnew (is : Items) : List Codes :=
  let subjects (ts : List PTok) : List Codes := (singles (formulaOf 0 (bodyOf ts))).getD []
  -- (`name`: the next formula is the name; `written`: it is, if `for` stands behind it)
  let rec go : (name written : Bool) → Items → List Codes
    | _, _, [] => []
    | name, written, .mt ts :: r =>
      (if name || (written && r.head?.any (·.isIn [w!"for"])) || r.head?.any (·.isIn [w!"denotes", w!"denote"]) then subjects ts else []) ++ go false false r
    | name, _, i :: r => go (i.isIn [w!"denote", w!"denoted"] || (name && i.isIn [w!"by"])) (i.isIn [w!"write"]) r
  -- (`We take a real number $x$.`: `1` behind the verb, `2` behind the article too)
  let rec chosen : Nat → Items → List Codes
    | _, [] => []
    | n, .mt ts :: r => (if n == 2 then (match mapName ts with | some f => letters f | none => subjects ts) else []) ++ chosen 0 r
    | n, i :: r => chosen (if i.isIn [w!"let", w!"fix", w!"consider", w!"choose", w!"take", w!"pick"] then 1
        else if n == 1 && i.isIn [w!"a", w!"an", w!"any", w!"some", w!"arbitrary", w!"two", w!"three", w!"real", w!"integers"] then 2
        else if n == 2 && !i.isIn [[44], w!"of", w!"in", w!"on", w!"with", w!"for", w!"to", w!"from", w!"such", w!"whose", w!"that", w!"over", w!"by"] then 2 else 0) r
  letLetters is ++ go false false is ++ chosen 0 is

def isDots (ts : List PTok) : Bool := !ts.isEmpty && ts.all fun t => match t.tok with | .cmd n => Math.wDots.contains n | _ => false

/-- Whether a name has a mark: `x'`, `\\lambda^*`. -/
def isFusedKey (k : Codes) : Bool := Math.isMarked (if k.head? == some 92 then k.drop 1 else k)

/-- The letters of a list such as `x_1,\dots,x_n` or `a,b_1`, without those of the subscripts. -/
def listedIn (ts : List PTok) : Option (List Codes) :=
  let rec go : Nat → List PTok → Option (List Codes)
    | 0, _ => none
    | f + 1, b =>
      let (x, r) := match splitTop (· == .msym 44) b with
        | some (x, _, r) => (x, some r)
        | none => (b, none)
      let own : Option (List Codes) := if isDots x then some [] else match x, defHead x with
        | t :: _, some h => if !h.args.isEmpty then none else match Math.fontLetter x with
          | some (k, _) => some [k]
          | none =>
            let isLetter : Bool := match t.tok with | .mvar _ => true | .cmd n => isLetterCmd n | _ => false
            if isLetter then some [symKey t] else none
        | _, _ => none
      match own, r with
      | some k, none => some k
      | some k, some r => (go f r).map (k ++ ·)
      | none, _ => none
  (go (ts.length + 1) ts).map (·.eraseDups)

/-- The letters of a list in a formula (`$x_1,\dots,x_n$`, `$a,b_1$`), without those of the subscripts. -/
def listed (ts : List PTok) : Option (List Codes) := listedIn (bodyOf ts)

/-- Whether a formula is made of statements that a logical sign joins in brackets, `((x>0)\land(y>0))`, `(x>0\iff y>0)`. -/
def joinsInBrackets (b : List PTok) : Bool :=
  let sign (p : PTok) : Bool := match p.tok with | .cmd n => (Math.wIff ++ Math.wImp ++ Math.wOr ++ Math.wAnd).contains n | _ => false
  let rec says : Nat → List PTok → Bool
    | 0, _ => false
    | f + 1, b =>
      let ps := partsTop sign 0 [] (trimSpaces b)
      if ps.length > 1 then ps.all (says f) else hasTopRel b || (insideParens (trimSpaces b)).any (says f)
  b.any sign && says 16 b

/-- A formula that says something: with a relation, of several rows, or made of such formulas in brackets (`joinsInBrackets`). Not `f\colon A\to B`. -/
def isStatement (ts : List PTok) : Bool := (mapName ts).isNone && match openFormula ts with
  | some (_, b, _) => hasTopRel b || joinsInBrackets b
  | none => true

/-- The relations of a formula outside its brackets. -/
def relsOf (ts : List PTok) : List Tok := ((withTop 0 (bodyOf ts)).filter fun (t, top) => top && isRelTok t.tok).map (·.1.tok)

def isLe (t : Tok) : Bool := [Tok.cmd w!"le", .cmd w!"leq", .cmd w!"leqslant"].contains t
def isGe (t : Tok) : Bool := [Tok.cmd w!"ge", .cmd w!"geq", .cmd w!"geqslant"].contains t
def isBound (t : Tok) : Bool := isLe t || isGe t || t == .msym 60 || t == .msym 62

def fm (pos : Nat) (ts : List PTok) : Item := .mt (formulaOf pos ts)

/-- A formula that introduces objects: their names, one by one, the sign (`1` for `\in`, `2` for `\subseteq`, `3` for a bound, `4` for the
colon of a signature, `$f,g\colon A\to B$`), and what stands after it. -/
def introOf (ts : List PTok) : Option (List (List PTok) × Nat × List PTok) := do
  let (l, e, d) ← splitTop (fun t => isRelTok t || t == .msym 58 || t == .cmd w!"colon") (bodyOf ts)
  let kind ← if e.tok == .cmd w!"in" then some 1 else if [w!"subseteq", w!"subset", w!"subsetneq"].any (e.tok == .cmd ·) then some 2
    else if isBound e.tok then some 3
    else if !isRelTok e.tok && (withTop 0 d).any (fun (t, top) => top && [Tok.cmd w!"to", .cmd w!"rightarrow", .cmd w!"longrightarrow"].contains t.tok) then some 4
    else none
  let rec names : Nat → List PTok → Option (List (List PTok))
    | 0, _ => none
    | f + 1, l =>
      let (x, r) := match splitTop (· == .msym 44) l with | some (x, _, r) => (x, some r) | none => (l, none)
      if (listed (formulaOf 0 x)).isNone || isDots x then none else
      match r with
      | some r => (names f r).map (x :: ·)
      | none => some [x]
  some (← names (l.length + 1) l, kind, d)

/-- The signature of one or several maps, `$f,g\colon A\to B$`. -/
def isSignature (ts : List PTok) : Bool := (introOf ts).any (·.2.1 == 4)

/-- A formula as it stands inside a sentence: a display that a step moves loses the punctuation at
its end. -/
def tidy (i : Item) : Item := match i with
  | .mt ts => match ts.head?.map (·.tok), openFormula ts with
    | some (Tok.begin _), some (o, b, c) => .mt (o ++ b ++ c.filter fun t => t.tok != .msym 46)
    | _, _ => i
  | _ => i

/-! ### Clauses -/

/-- The verbs of a statement: those of `Grammar.statementVerbForms`, and a few that have one form here. -/
def verbWords : List Codes := Grammar.statementVerbs ++ [w!"can", w!"cannot", w!"maps", w!"splits", w!"acts", w!"assumes", w!"takes"]

/-- Verbs of a subject of several objects. -/
def pluralVerbs : List Codes := Grammar.statementVerbForms.map (·.2)

/-- Verbs of a subject of one object. -/
def singularVerbs : List Codes := [w!"can", w!"cannot"] ++ verbWords.filter (·.getLast? == some 115)

/-- Verbs of one object, each with its form for several, without `is` and `does`. -/
def verbForms : List (Codes × Codes) := Grammar.statementVerbForms.filter fun f => ![w!"is", w!"does"].contains f.1

/-- Whether the subject `$x$, $y$ and $z$` goes on here after its first formula, up to its verb. -/
def subjectGoesOn : Nat → Items → Bool
  | 0, _ => false
  | f + 1, is =>
    let next (r : Items) : Bool := r.head?.any (·.isIn pluralVerbs) || subjectGoesOn f r
    match is with
    | .ot t :: .mt _ :: r => t.tok == .punct 44 && next r
    | .ot t :: .wd a _ :: .mt _ :: r => t.tok == .punct 44 && a == w!"and" && next r
    | .wd a _ :: .mt _ :: r => a == w!"and" && next r
    | _ => false

/-- Words after a formula with which its noun phrase goes on: the formula does not start a clause. -/
def goesOn : List Codes := [w!"and", w!"or", w!"with", w!"without", w!"such", w!"in", w!"of", w!"on", w!"for", w!"to", w!"from",
  w!"by", w!"satisfying", w!"where", w!"which", w!"that", w!"if", w!"when", w!"whenever", w!"as", w!"at", w!"over", w!"under",
  w!"into", w!"between", w!"then", w!"but", w!"so", w!"iff", w!"provided", w!"unless", w!"respectively", w!"whose", w!"modulo",
  w!"a", w!"an", w!"the", w!"be", w!"not"]

/-- Whether the `even` at the end of `a` belongs to an `if` after it, as in `$n$ is positive even if $k<0$`, and is no adjective. -/
def endsEven (a : Items) : Bool := (a.getLast?).any (·.key == w!"even") && !(a.dropLast.getLast?).any (·.isIn Grammar.beforeEven)

/-- Whether a verb stands before the next comma. -/
def verbAhead (is : Items) : Bool := (is.takeWhile fun i => !(i.isIn [[44], [59]])).any fun i =>
  i.isIn verbWords || (match i with | .mt ts => isStatement ts | _ => false)

/-- Whether a clause starts here. -/
def startsClause (is : Items) : Bool := match is with
  | .mt ts :: rest => (match rest with
    | .wd w _ :: _ => !goesOn.contains w || (isStatement ts && ![w!"be", w!"a", w!"an", w!"the"].contains w) || subjectGoesOn (rest.length + 1) rest
    | _ => isStatement ts || subjectGoesOn (rest.length + 1) rest)
  | .wd w _ :: rest =>
    if [w!"we", w!"there", w!"every", w!"each", w!"no", w!"both", w!"either", w!"neither", w!"it", w!"its", w!"one", w!"exactly",
        w!"all", w!"any", w!"if", w!"none", w!"the", w!"a", w!"an", w!"some", w!"at", w!"so", w!"they", w!"their", w!"for"].contains w then verbAhead rest
    else false
  | _ => false

def binderWords : List Codes := [w!"there", w!"exists", w!"exist", w!"some", w!"every", w!"all", w!"each", w!"any", w!"no", w!"such", w!"many"]

/-- Words of a clause that has an unknown (`the equation $x^2=a$ has a real solution`): every letter
of it may be the unknown. -/
def unknownWords : List Codes := [w!"equation", w!"equations", w!"system", w!"solution", w!"solutions", w!"root", w!"roots", w!"zero", w!"zeros",
  w!"zeroes", w!"unknown", w!"unknowns", w!"variable", w!"variables"]

/-- The letters that a clause binds: those after its first word that binds, unless they are known. -/
def boundIn (avoid : List Codes) (is : Items) : List Codes :=
  (lettersIn (if has unknownWords is then is else is.dropWhile fun i => !i.isIn binderWords)).filter (!avoid.contains ·)

/-- The letters that a formula like `$x,y\in A$` introduces. -/
def introNames (ts : List PTok) : List Codes := match introOf ts with | some (ns, _, _) => ns.flatMap letters | none => []

/-- `$x\in A$ and $y\in B$ are …`: one subject, not two clauses (`cur`: what is before `and`, `r`: what is after it); so is `$x\in A$, $y$ and $z$
are …`. Not `$x\in A$ and $y\in A$ and $x$ and $y$ are …`, where the letters stand again as the subject of the last clause. -/
def oneSubject (seen : List Codes) (cur r : Items) : Bool := match cur.getLast?, r with
  | some (.mt s), .mt ts :: r' =>
    let run := r'.takeWhile fun x => x.isM || x.key == [44] || x.key == w!"and"
    let objs := ts :: run.filterMap fun x => match x with | .mt t => some t | _ => none
    let introduced := seen ++ (s :: objs).flatMap introNames
    let plain := objs.filter fun t => !isStatement t && !isSignature t
    let again : Bool := !plain.isEmpty && plain.all fun t => (letters t).all introduced.contains
    let opens : Bool := isStatement ts || isSignature ts || (introOf s).any (·.2.1 != 3)
    (r'.head?.any (·.isIn pluralVerbs) && (splitTop (· == .msym 44) (bodyOf ts)).isNone) || (opens && subjectGoesOn (r'.length + 1) r' && !again)
  | _, _ => false

/-- The letter that a noun phrase gives its objects: `k` of `smallest integer $k$ with`, none in `smallest divisor of $n$ with`. -/
def ownLetter : Bool → Items → Option Codes
  | _, [] => none
  | names, .mt ts :: r => if names then (letters ts).head? else ownLetter false r
  | _, i :: r => if i.isIn [w!"with", w!"satisfying", w!"such", w!"so", w!"for", w!"which", w!"that", w!"whose", w!"where"] then none else
      ownLetter (match i with | .wd w _ => !Grammar.complementWords.contains w || Grammar.superlatives.contains w | _ => false) r

/-- The letter for the number that a description describes, where the pieces end in the condition of the description: `k` in `$m$ is the smallest
integer $k$ with $k>3$`, and its own letter (`true`); `m` in `$m$ is the smallest integer with $m>3$`. -/
def describedIn (cur : Items) : Option (Codes × Bool) := do
  if !Grammar.conditionOpen 0 false (flat cur) then none
  let (a, _, np) ← cutLast [ph!"is the", ph!"are the", ph!"be the", ph!"denote the", ph!"denotes the"] cur
  match ownLetter false np <|> ((after [ph!"number of", ph!"set of"] np).bind (ownLetter true)) with
  | some k => some (k, true)
  | none => match a.getLast? with
    | some (.mt ts) => (letters ts).head?.map (·, false)
    | _ => none

/-- Whether a statement speaks of the letter `k` of the text before it, and does not introduce one of its own (`$r$ is the largest integer $k$ with
$k<5$`). -/
def speaksOf (k : Codes) (r : Items) : Bool :=
  let rec go : Items → Items → Bool
    | _, [] => false
    | before, i :: rest => match i with
      | .mt ts => if !(letters ts).contains k then go [] rest else
          let ws := before.map (·.key)
          let noun : Bool := ws.head?.any fun w => !(Grammar.complementWords ++ goesOn).contains w
          !(noun && ws.any fun w => w != w!"the" && (binderWords ++ Grammar.superlatives ++ [w!"a", w!"an", w!"of"]).contains w)
      | .wd w _ => go (if verbWords.contains w then [] else i :: before) rest
      | _ => go [] rest
  go [] r

/-- Whether a word of the pieces binds. Not the `such that` of the one number whose condition they end in, `$m$ is the smallest integer $k$ such that
$k>3$`: behind `and`, the letter `k` says what goes on with the condition (`speaksOf`), as behind `with`. -/
def binds (cur : Items) : Bool := has binderWords cur && match cut [ph!"such that"] cur with
  | some (a, _, r) => has binderWords (a ++ r) || (describedIn cur).isNone ||
      !((cutLast [ph!"is the", ph!"be the", ph!"denote the", ph!"denotes the"] a).any fun (_, _, np) => np.head?.any (·.isIn (w!"only" :: w!"unique" :: Grammar.superlatives)))
  | none => true

/-- The clauses of `A, B, and C`: a comma or an `and` separates two of them where the part before it
is a clause and one starts after it. In a part with a word that binds, `and` may go on with what is
bound, so nothing is split there. Nor in the condition of a description, `$m$ is the smallest integer $k$ with $k>3$ and $k^2\ne25$`: it goes on with
what is said of the letter of the description, up to a comma, and its own letter `k` stands nowhere else. `seen`: the letters that the clauses before
introduce. -/
def clauses : Nat → List Codes → Items → Items → List Items
  | 0, _, cur, is => [cur ++ is]
  | _, _, cur, [] => [cur]
  | f + 1, seen, cur, i :: rest =>
    let sep : Option Items :=
      if i.key == [44] then (match rest with
        | .wd w _ :: r => if w == w!"and" then some r else some rest
        | _ => some rest)
      else if i.key == w!"and" then some rest else none
    let r := sep.map fun r => (after [ph!"that"] r).getD r
    let r := r.filter fun r => !oneSubject seen cur r
    match r with
    | some r =>
      -- (a signature alone is a clause of a condition, `$f\colon A\to B$ and $f$ is …`)
      let whole : Bool := startsClause cur || (match cur with | [.mt s] => isSignature s | _ => false)
      let within : Bool := (describedIn cur).any fun (k, own) => (own || i.key != [44]) && speaksOf k r
      if whole && startsClause r && !binds cur && !within then
        cur :: clauses f (seen ++ cur.flatMap fun x => match x with | .mt ts => introNames ts | _ => []) [] r
      else clauses f seen (cur ++ [i]) rest
    | none => clauses f seen (cur ++ [i]) rest

def clausesOf (is : Items) : List Items := clauses (is.length + 1) [] [] is

/-! ### The front of a statement -/

/-- Where a phrase in front of a statement ends (`is`, the words after its first one): at the first comma before a clause. Where a comma before `we have`
or `there is` follows, the clauses up to it are a list of conditions: `For every $x$ with $x>0$, $x<1$, and $x\ne a$, we have $A$`. -/
def frontEnd (is : Items) : Option Nat := do
  let i ← (List.range is.length).find? fun i => (is[i]?).any (·.key == [44]) && startsClause (is.drop (i + 1))
  let stated : List (List Codes) := [ph!", we have", ph!", we also have", ph!", we get", ph!", we obtain", ph!", it holds", ph!", there is", ph!", there are",
    ph!", there exists", ph!", there exist", ph!", one has"]
  let others : List Codes := [w!"if", w!"iff", w!"since", w!"because", w!"as", w!"when", w!"whenever", w!"for", w!"every", w!"each", w!"all", w!"so", w!"hence",
    w!"thus", w!"therefore", w!"there", w!"then", w!"let", w!"we", w!"from", w!"which", w!"while", w!"whereas", w!"but", w!"unless", w!"provided", [59]]
  match (List.range is.length).find? fun k => k > i && stated.any (starts · (is.drop k)) with
  | some k => if has others ((is.take k).drop i) then some i else some k
  | none => some i

/-- Where a phrase in front of a statement ends that has no comma behind it, `For every real number $x$ we have $A$, because $B$` (`is`, the words after its first
one): at the first `we have`, `it holds`, `there is`, … -/
def bareEnd (is : Items) : Option Nat := do
  let stated : List (List Codes) := [ph!"we have", ph!"we also have", ph!"we get", ph!"we obtain", ph!"it holds", ph!"one has", ph!"there is", ph!"there are",
    ph!"there exists", ph!"there exist"]
  let joint : List Codes := [w!"that", w!"and", w!"or", w!"but", w!"if", w!"then", w!"where", w!"which", w!"whom", w!"such", w!"with", w!"for", w!"whenever", w!"when",
    w!"unless", w!"because", w!"since", w!"as", w!"so", w!"hence", w!"thus", w!"of", w!"to", w!"in", w!"not", [44]]
  let k ← (List.range is.length).find? fun k => stated.any (starts · (is.drop k))
  if 0 < k && (is[k - 1]?).any (!·.isIn joint) && !has [[44], w!"if", w!"then", w!"whenever"] (is.take k) then some k else none

/-- The front of a statement, its binders and conditions (`For every integer $n$,`, `If $n$ is odd,
then`), and the statement. `Then` at the start of a sentence says nothing. -/
def front : Nat → Items → Items × Items
  | 0, is => ([], is)
  | f + 1, is => match is with
    | .wd w t :: rest =>
      let clauseComma : Option Nat := frontEnd rest
      -- (`For every $x>1$, because $A$, $B$`)
      let reasonComma : Option Nat := (List.range rest.length).find? fun i => (rest[i]?).any (·.key == [44]) &&
        [ph!"since", ph!"because", ph!"as", ph!"from", ph!"in view of", ph!"by virtue of", ph!"in light of"].any (starts · (rest.drop (i + 1)))
      if w == w!"then" then front f (dropComma rest)
      else if let some k := (if w == w!"for" && ((clauseComma <|> reasonComma).isSome || has [w!"since", w!"because"] rest) then bareEnd rest else none) then
        if !(rest.take k).any (·.isM) then ([], is) else
        let (p, b) := front f (rest.drop k)
        (.wd w t :: rest.take k ++ say t.pos ph!"," ++ p, b)
      else if w == w!"for" then
        match (match clauseComma, reasonComma with | some i, some j => some (min i j) | some i, none => some i | none, j => j) with
        | some i =>
          if !(rest.take i).any (·.isM) then ([], is) else
          let (p, b) := front f (rest.drop (i + 1))
          (.wd w t :: rest.take (i + 1) ++ p, b)
        | none => ([], is)
      else if w == w!"if" then
        let part (i j : Nat) : Items × Items :=
          let (p, b) := front f (dropComma (rest.drop j))
          (.wd w t :: dropCommaEnd (rest.take i) ++ say t.pos ph!", then" ++ p, b)
        match rest.findIdx? (·.key == w!"then") with
        | some i => if has [w!"if"] (rest.take i) then ([], is) else part i (i + 1)
        | none => match clauseComma with
          | some i => if has [w!"if"] (rest.take i) then ([], is) else part i (i + 1)
          | none => ([], is)
      else ([], is)
    | _ => ([], is)

/-- The front with one more condition. -/
def addCond (pre cond : Items) : Option Items :=
  let p := posOf cond
  match cutLast [ph!"if"] pre with
  | some (a, _, r) =>
    if (r.getLast?.map (·.key)) != some w!"then" then none else
    let old := dropCommaEnd r.dropLast
    if has ([w!"or", w!"then"] ++ binderWords) old || has [w!"or"] cond then none
    else some (a ++ say p ph!"if" ++ old ++ say p ph!"and" ++ cond ++ say p ph!", then")
  | none => some (pre ++ say p ph!"if" ++ cond ++ say p ph!", then")

/-- What the steps know of the place of a sentence. -/
structure Ctx where
  /-- The symbols that are bound or defined there. -/
  avoid : List Codes := []
  /-- The symbols that a sentence introduces which is not read: `If $q>2$, …` is about that `q`. -/
  unread : List Codes := []
  /-- The sentence before it in the same result. -/
  prev : List PTok := []
  /-- Whether it is a sentence of a result. -/
  inResult : Bool := true
  /-- Whether it is a sentence of a proof. -/
  inProof : Bool := false
  /-- Whether it may define something: a sentence of the running text or of a definition. -/
  defining : Bool := false
  /-- Whether a type of the article is in force there, `Let $K$ be an ordered field.`: a letter that nothing introduces may be an element of it. -/
  types : Bool := false
  /-- The letters of each statement that the steps have split off behind it: a `let` in the place of this sentence would hold for them too. -/
  later : List (List Codes) := []
  /-- The letters that the sentences in front of it introduce which the steps have split off: `x` for the second one of `Let $x\in A$. If $x$ is an
  integer, …` -/
  given : List Codes := []
  /-- Those that a condition in front of it names, split off as well, which says no noun of them: `a` and `b` of `If $ab$ is odd, then the integers $a$ and $b$ are odd.` -/
  conds : List Codes := []
  /-- Whether the sentence before it states a contradiction. -/
  refuted : Bool := false

def new (c : Ctx) (ts : List PTok) : List Codes := (letters ts).filter (!c.avoid.contains ·)

/-- Whether a statement may become a `let` about the letters `ls` and what is said of them: not in front of a statement that names none of them, as in `each
element $x$ of $A$ is positive, and $B$ is not empty`. (`$B$ is not empty` would hold only if there is such an `x`.) -/
def Ctx.mayLet (c : Ctx) (ls : List Codes) : Bool := c.later.all fun s => ls.any s.contains

/-- The rewritings of a sentence: each a list of sentences that say the same together. -/
abbrev Step := List (List Items)

/-! ### Words that say nothing -/

/-- Words at the start of a sentence that join it to the text before it and say nothing about its content. An assumption after one of them
is added to those before it (`Thus suppose that $B$`). -/
def joins : List (List Codes) := [ph!"moreover", ph!"furthermore", ph!"in addition", ph!"additionally", ph!"also", ph!"besides", ph!"further",
  ph!"hence", ph!"thus", ph!"therefore", ph!"so", ph!"consequently", ph!"accordingly", ph!"as a consequence", ph!"as a result", ph!"indeed", ph!"and"]

/-- Such words before a statement only: after `Similarly,` or `But`, `suppose that $B$` may begin another case, and the sentence is not read.
`Equivalently,` claims an equivalence, `In this case,` refers to a case, and `In general,` may end a condition: they are not here. -/
def places : List (List Codes) := [ph!"similarly", ph!"likewise", ph!"analogously", ph!"conversely", ph!"finally", ph!"lastly", ph!"next", ph!"now",
  ph!"first", ph!"firstly", ph!"second", ph!"secondly", ph!"third", ph!"thirdly", ph!"again", ph!"in particular", ph!"in fact", ph!"in turn",
  ph!"more precisely", ph!"precisely", ph!"specifically", ph!"explicitly", ph!"clearly", ph!"obviously", ph!"evidently", ph!"trivially",
  ph!"certainly", ph!"naturally", ph!"actually", ph!"of course", ph!"on the other hand", ph!"on the contrary", ph!"by contrast",
  ph!"in contrast", ph!"however", ph!"nevertheless", ph!"nonetheless", ph!"still", ph!"yet", ph!"but", ph!"in short", ph!"in summary",
  ph!"in conclusion", ph!"to summarize", ph!"to sum up", ph!"altogether", ph!"overall", ph!"unfortunately", ph!"fortunately",
  ph!"interestingly", ph!"remarkably", ph!"surprisingly", ph!"importantly", ph!"notably", ph!"meanwhile", ph!"as before", ph!"as above",
  ph!"as we have seen", ph!"as we saw", ph!"as noted above", ph!"as mentioned above", ph!"as observed above", ph!"as shown above",
  ph!"by definition", ph!"by assumption", ph!"by hypothesis", ph!"by construction", ph!"that is to say", ph!"put differently", ph!"put another way",
  ph!"stated differently", ph!"stated otherwise", ph!"said differently", ph!"differently put"]

/-- Whether a sentence of its own starts here: with a formula, or with a word that opens one. In `Precisely one element of $A$ is positive` and
`First elements of $A$ are …`, the first word belongs to the words after it. -/
def opensSentence (is : Items) : Bool := match is with
  | .mt _ :: _ => true
  | .wd w _ :: rest => [w!"we", w!"it", w!"this", w!"there", w!"the", w!"a", w!"an", w!"every", w!"each", w!"all", w!"any", w!"no", w!"both",
      w!"either", w!"neither", w!"if", w!"whenever", w!"for", w!"since", w!"because", w!"as", w!"from", w!"by", w!"let", w!"suppose", w!"assume",
      w!"note", w!"notice", w!"observe", w!"recall", w!"fix", w!"take", w!"choose", w!"consider"].contains w ||
    (w == w!"one" && rest.head?.any (·.isIn [w!"has", w!"gets", w!"obtains", w!"sees", w!"finds", w!"checks", w!"can", w!"may", w!"must", w!"then",
      w!"also", w!"easily"]))
  | _ => false

/-- Whether the sentence makes an assumption: `suppose that`, `we may assume that`. -/
def assumes (is : Items) : Bool :=
  has [w!"suppose", w!"assume"] ((is.takeWhile fun i => !i.isM && !i.isIn [w!"if", w!"when", w!"whenever", w!"since", w!"for", w!"because"]).take 12)

/-- Adverbs inside a phrase like `it follows that`: `it then follows that`, `note, however, that`. -/
def insideAdverbs : List (List Codes) := [ph!"also", ph!"then", ph!"thus", ph!"therefore", ph!"thereby", ph!"hence", ph!"now", ph!"further",
  ph!"furthermore", ph!"moreover", ph!"again", ph!"first", ph!"next", ph!"finally", ph!"easily", ph!"immediately", ph!"readily", ph!"clearly",
  ph!"indeed", ph!"directly", ph!"already", ph!"however", ph!"in particular", ph!"in fact", ph!"in addition", ph!"in turn", ph!"of course"]

/-- What follows the words `ws`, with adverbs between them. -/
def afterWords (ws : List Codes) (is : Items) : Option Items :=
  let adverb : List (List Codes) := insideAdverbs.map (fun a => [44] :: a ++ [[44]]) ++ insideAdverbs
  let rec adverbs : Nat → Items → Items
    | 0, is => is
    | f + 1, is => match after adverb is with | some r => adverbs f r | none => is
  let rec go : List Codes → Items → Option Items
    | [], is => some is
    | w :: ws, i :: r => if i.key == w then go ws (if ws.isEmpty then r else adverbs 3 r) else none
    | _ :: _, [] => none
  go ws is

/-- Verbs with which `this` or `which` states a consequence. -/
def impliesWords : List Codes := [w!"implies", w!"shows", w!"means", w!"proves", w!"gives", w!"yields", w!"establishes", w!"ensures", w!"guarantees",
  w!"entails"]

/-- Phrases that announce the statement after them, `we see that $A$`, `it is clear that $A$`, `this shows that $A$`: the sentence states `$A$`. -/
def announcements : List (List Codes) :=
  let that (subject : List Codes) (verbs : List (List Codes)) : List (List Codes) := verbs.map fun v => subject ++ v ++ [w!"that"]
  let point : List (List Codes) := [ph!"note", ph!"notice", ph!"observe", ph!"recall", ph!"remark"]
  let check : List (List Codes) := [ph!"see", ph!"check", ph!"verify", ph!"show", ph!"prove"]
  let checked : List (List Codes) := [ph!"seen", ph!"checked", ph!"verified", ph!"shown", ph!"proved", ph!"proven"]
  that [] point ++ that ph!"let us" (point ++ [ph!"show", ph!"prove"]) ++
  that ph!"we" (point ++ [ph!"see", ph!"find", ph!"know", ph!"conclude", ph!"deduce", ph!"infer", ph!"obtain", ph!"get", ph!"claim", ph!"prove",
    ph!"show", ph!"emphasize", ph!"stress", ph!"point out", ph!"have seen", ph!"have shown", ph!"have proved", ph!"have proven", ph!"will prove",
    ph!"shall prove", ph!"will show", ph!"shall show"] ++ check.map (ph!"can" ++ ·)) ++
  that ph!"one" ([ph!"has", ph!"gets", ph!"obtains", ph!"sees", ph!"finds", ph!"checks", ph!"verifies"] ++ check.map (ph!"can" ++ ·)) ++
  that ph!"it" [ph!"follows", ph!"turns out"] ++
  that ph!"it is" ([ph!"clear", ph!"obvious", ph!"evident", ph!"immediate", ph!"apparent", ph!"known", ph!"well known", ph!"well - known",
    ph!"a fact"] ++ checked ++ (check.flatMap fun v => [ph!"easy to" ++ v, ph!"straightforward to" ++ v, ph!"not hard to" ++ v, ph!"not difficult to" ++ v])) ++
  that ph!"it can be" checked ++
  that ph!"this" (impliesWords.map ([·])) ++
  [ph!"our claim is that", ph!"the claim is that", ph!"this is because", ph!"this is so because", ph!"this holds because", ph!"this holds since", ph!"this follows because", ph!"this follows since",
   ph!"this follows from the fact that"]

/-- Words of an announcement that draws a consequence from the statement before it: `it follows that`, `we conclude that`. -/
def drawingWords : List Codes := [w!"follows", w!"conclude", w!"deduce", w!"infer", w!"obtain", w!"obtains", w!"get", w!"gets"]

/-- What follows a verb of consequence: after `that`, or a formula that says something (`this implies $x>0$`). -/
def afterVerb (ws : List Codes) (is : Items) : Option Items :=
  afterWords (ws ++ [w!"that"]) is <|> match afterWords ws is with
    | some (.mt ts :: r) => if isStatement ts then some (.mt ts :: r) else none
    | _ => none

/-- The sentence without the words that only open it, where it starts with such words. A word without a comma is one of them only if a sentence
starts after it. `More generally,` may give up the conditions that stand before it: it says nothing only where the sentence introduces its
objects with a quantifier. -/
def afterOpening (is : Items) : Option Items :=
  let free : List (List Codes) := [ph!"hence", ph!"thus", ph!"therefore", ph!"and", ph!"but", ph!"moreover", ph!"consequently", ph!"furthermore"]
  let word (ps : List (List Codes)) : Option Items := (ps.find? fun p => starts p is &&
    (free.contains p || (is[p.length]?).any (·.key == [44]) || opensSentence (is.drop p.length))).map fun p => dropComma (is.drop p.length)
  match word joins with
  | some r => some r
  | none => match word places with
    | some r => if assumes r then none else some r
    | none => match after [ph!"more generally ,"] is with
      | some r =>
        let every : List Codes := [w!"every", w!"each", w!"all", w!"any", w!"no"]
        if r.head?.any (·.isIn every) || (r.head?.any (·.key == w!"for") && (r[1]?).any (·.isIn every)) then some r else none
      | none => announcements.findSome? (afterWords · is) <|> impliesWords.findSome? fun v => afterVerb [w!"this", v] is

/-- The sentence without `Then` and the words that open it (`afterOpening`), one after the other: `Then, clearly, $A$`, `Hence it follows that $A$`. -/
def withoutOpenings : Nat → Items → Items
  | 0, is => is
  | f + 1, is => match (after [ph!"then"] is).map dropComma <|> afterOpening is with
    | some r => withoutOpenings f r
    | none => is

def fillers : List Codes := [w!"also", w!"still", w!"again", w!"necessarily", w!"automatically", w!"clearly", w!"obviously",
  w!"evidently", w!"certainly", w!"therefore", w!"thus", w!"hence", w!"consequently", w!"indeed", w!"moreover", w!"furthermore",
  w!"then", w!"always", w!"actually", w!"trivially", w!"accordingly", w!"similarly"]

/-- The sentence without the words that say nothing: an adverb after a verb or after `then` (`is also
even`, `is itself a prime`), and `as well` or `too` at the end. After `not` an adverb changes the
meaning (`not necessarily`): it stays there. -/
def clean (is : Items) : Items :=
  let rec go : Codes → Items → Items
    | _, [] => []
    | prev, i :: rest =>
      let filler := (fillers.contains i.key && [w!"is", w!"are", w!"has", w!"have", w!"we", w!"then", w!"one", w!"be"].contains prev && !rest.isEmpty) ||
        (i.key == w!"itself" && [w!"is", w!"are"].contains prev && !rest.isEmpty) ||
        -- (not in `we now assume that`, where it may begin another case)
        (i.key == w!"now" && ([w!"is", w!"are", w!"has", w!"have"].contains prev || (prev == w!"we" && rest.head?.any (·.key == w!"have"))) && !rest.isEmpty) ||
        (i.key == w!"must" && prev == w!"we" && (rest.head?.any (·.key == w!"have")))
      if filler then go prev rest else i :: go i.key rest
  let is := go [] is
  match cutLast [ph!"as well", ph!"too"] is with
  | some (a, _, []) => dropCommaEnd a
  | _ => is

/-- The words that say of a condition that it is added to those before it. -/
def addingWords : List (List Codes) := [ph!"in addition to this", ph!"in addition", ph!"moreover", ph!"furthermore", ph!"additionally", ph!"further",
  ph!"besides", ph!"also"]

/-- `If, in addition, $x<1$, …`, `If $n$ is also even, …`, `If $n$ is even as well, …`: the sentence without the words that say that its
condition is added to those before it. Not `also` after an `and` of the same condition, which speaks of that condition. -/
def adding (is : Items) : Option Items := do
  let (a, w, r) ← cut [ph!"if", ph!"whenever", ph!"when"] is
  let words (r : Items) : Option Items := (after (addingWords.map ([44] :: ·)) r <|> after addingWords r).map dropComma
  let pre := a ++ say (posOf r) w
  match words r with
  | some r' => some (pre ++ r')
  | none =>
    let hasThen := has [w!"then"] r
    let ends (r : Items) : Bool := match r.head? with | some i => i.key == [44] || i.key == w!"then" | none => true
    let rec go : Codes → Items → Option Items
      | _, [] => none
      | prev, i :: rest =>
        if i.isIn [w!"then", w!"and", w!"or", w!"but", w!"that", w!"for", w!"every", w!"there"] then none else
        let verb := [w!"is", w!"are", w!"has", w!"have"].contains prev
        match (if verb then words (i :: rest) else none) with
        | some r' => some r'
        | none => match (after [ph!"as well", ph!"too"] (i :: rest)).bind fun r' => if ends r' then some r' else none with
          | some r' => some r'
          | none => if i.key == [44] && !hasThen then none else (go i.key rest).map (i :: ·)
    (go [] r).map (pre ++ ·)

/-- How the first words of a sentence introduce its letters, after the phrases that place it in the text; for a statement without such words, how
the condition after it does (`$x^2>x$ whenever $x>1$`). -/
def sentenceLead (is : Items) : Grammar.Lead :=
  let rec skip : Nat → Items → Items
    | 0, is => is
    | f + 1, is => match (after [ph!"then"] is).map dropComma <|> afterOpening is with
      | some r => skip f r
      | none => is
  match skip 4 is with
  | .wd w _ :: rest =>
    let every : List Codes := [w!"every", w!"each", w!"all", w!"any", w!"no"]
    if [w!"if", w!"when", w!"whenever", w!"provided", w!"unless", w!"suppose", w!"assume"].contains w then
      (if w == w!"suppose" || w == w!"assume" then .keep else .cond)
    else if w == w!"for" then (if rest.head?.any (·.isIn every) then .every else .range)
    else if every.contains w then .every
    else if [w!"let", w!"fix", w!"consider", w!"choose", w!"take", w!"pick", w!"given"].contains w then .keep
    else behind rest
  | rest => behind rest
where
  behind (is : Items) : Grammar.Lead :=
    let words (ws : List Codes) : Bool := is.any (·.isIn ws)
    if words [w!"if", w!"when", w!"whenever", w!"provided"] &&
      !words [w!"for", w!"every", w!"each", w!"all", w!"any", w!"no", w!"there", w!"let", w!"such"] then .cond else .other

/-- What the words of a sentence say of the assumptions before it. -/
def turnOf (is : Items) : Grammar.Turn :=
  let front := is.takeWhile fun i => !i.isM && !i.isIn [w!"that"]
  let assuming : List Codes := [w!"suppose", w!"assume", w!"supposing", w!"assuming"]
  { converse := has [w!"conversely"] (front.take 4)
    first := has [w!"first", w!"firstly"] front && has assuming front
    costless := (cut [ph!"without loss of generality", ph!"without any loss of generality", ph!"without restriction", ph!"wlog"] front).isSome ||
      (has [w!"may", w!"can"] front && has assuming front)
    next := has [w!"now", w!"next", w!"then", w!"secondly", w!"second", w!"third", w!"finally", w!"lastly"] front
    opposite := has [w!"conversely", w!"instead", w!"otherwise"] front ||
      (cut [ph!"on the other hand", ph!"in the other case", ph!"in the second case", ph!"in the remaining case"] front).isSome
    assumes := has (assuming ++ [w!"case", w!"cases"]) is
    concludes := has [w!"hence", w!"thus", w!"therefore", w!"consequently", w!"accordingly", w!"conclude", w!"deduce", w!"infer", w!"conclusion", w!"altogether",
        w!"contradiction"] front || (is.head?.any (·.isIn [w!"so"])) || (has [w!"follows"] front && !has [w!"from", w!"by"] front) ||
      (cut [ph!"and so", ph!"as a consequence", ph!"as a result", ph!"in consequence"] front).isSome ||
      (front.head?.any (·.isIn [w!"this", w!"these", w!"which"]) && has ([w!"show", w!"prove", w!"imply", w!"give", w!"yield", w!"ensure", w!"guarantee"] ++ impliesWords) front) }

/-- The names of the maps that a sentence writes with their signature, `$f\colon A\to B$`. -/
def signatureLetters (is : Items) : List Codes := is.flatMap fun i => match i with
  | .mt ts => (match mapName ts with | some f => letters f | none => [])
  | _ => []

def cleanStep (is : Items) : Step :=
  let out := clean ((afterOpening is).getD is)
  if out == is || out.isEmpty then [] else [[out]]

/-- `This contradiction shows that $x<1$.`, `This is a contradiction which proves the claim.`, `By contradiction, $x<1$.`, `Since this is absurd, we have
$x<1$.`, `This contradicts the choice of $x$.`: the contradiction, and then the statement, which is said without the assumption that it ends. Where
the sentence before has stated the contradiction, the statement alone. -/
def contradictionStep (c : Ctx) (is : Items) : Step := (do
  let is := ((after [ph!"but", ph!"and", ph!"hence", ph!"thus", ph!"therefore", ph!"however", ph!"so", ph!"consequently", ph!"now", ph!"finally"] is).map
    dropComma).getD is
  if !has Grammar.wAbsurd is then none
  let p := posOf is
  let one (ws : List (List Codes)) (r : Items) : Items := ((after ws r).map dropComma).getD r
  -- the statement, without the words in front of it that say nothing; not an assumption or a choice
  let statement (r : Items) : Option Items :=
    let r := one [ph!"that"] (one [ph!"we conclude", ph!"we deduce", ph!"we infer", ph!"we see", ph!"we obtain", ph!"we get", ph!"it follows", ph!"we must have",
      ph!"we have"] (dropComma r))
    if r.isEmpty || r.head?.any (·.isIn [w!"suppose", w!"assume", w!"let", w!"consider", w!"take", w!"choose", w!"fix", w!"pick", w!"we", w!"a", w!"the"] ) &&
        !startsClause r then none
    else some (say p [w!"hence", [44]] ++ r)
  -- behind a verb such as `shows`: a statement, or words for what is proved (`proves the claim`), which state nothing (`none`)
  let consequence (r : Items) : Option (Option Items) := do
    let v :: r := one insideAdverbs r | none
    if !(v.isIn impliesWords || v.isIn [w!"completes", w!"finishes", w!"concludes", w!"ends", w!"settles"]) then none
    match after [ph!"that"] r with
    | some a => (statement a).map some
    | none => match r with
      | .mt ts :: _ => if isStatement ts then (statement r).map some else none
      | _ =>
        let ws := r.filterMap fun i => match i with | .wd w _ => some w | _ => none
        if ws.length == r.length && ws.length ≤ 4 && ws.getLast?.any [w!"claim", w!"assertion", w!"statement", w!"lemma", w!"theorem", w!"proposition", w!"corollary",
          w!"result", w!"proof", w!"case", w!"step"].contains then some none else none
  let made := say p ph!"we obtain a contradiction"
  -- the contradiction that the words speak of, and that no sentence of its own has stated
  let named (a : Option Items) : List Items := match a with
    | some a => if c.refuted then [a] else [made, a]
    | none => if c.refuted then [say p ph!"the proof is by contradiction"] else [made]
  let absurd (r : Items) : Bool := (Grammar.wContradiction.any fun ws => starts ws r && r.length == ws.length)
  match after [ph!"this contradiction", ph!"the contradiction", ph!"our contradiction"] is with
  | some r => (consequence r).map named
  | none =>
  match after [ph!"by this contradiction", ph!"by the contradiction", ph!"by contradiction", ph!"by a contradiction", ph!"from this contradiction",
      ph!"from the contradiction", ph!"because of this contradiction"] is with
  | some r => (statement r).map fun a => named (some a)
  | none =>
  -- (`we conclude by contradiction that $A$`)
  match after ([ph!"we conclude", ph!"we deduce", ph!"we infer", ph!"we obtain", ph!"we get", ph!"it follows", ph!"this shows", ph!"this proves"].map (· ++
      ph!"by contradiction that")) is with
  | some r => (statement r).map fun a => named (some a)
  | none =>
  -- (`since this is absurd, $A$`)
  match (if starts ph!"since" is || starts ph!"as" is || starts ph!"because" is then is.findIdx? (·.key == [44]) else none) with
  | some i =>
    let a := (is.take i).drop 1
    if !absurd a then none else (statement (is.drop (i + 1))).map fun b => [a, b]
  | none =>
  -- (`this is a contradiction which shows that $A$`, `…, a contradiction, and this proves the claim`)
  match cut [ph!", which", ph!"which", ph!", and this", ph!"and this", ph!", and", ph!"and"] is with
  | some (a, _, r) =>
    if a.isEmpty || !has Grammar.wAbsurd a then none else (consequence r).map fun b => a :: b.toList
  | none =>
  -- (`this contradicts the choice of $x$`)
  match after [ph!"this contradicts", ph!"which contradicts", ph!"this is in contradiction to", ph!"this is a contradiction to", ph!"this is a contradiction with"] is with
  | some r =>
    if r.isEmpty || r.any (·.isIn [[44], [59], w!"if", w!"unless", w!"only", w!"so", w!"hence", w!"which", w!"when", w!"whenever"]) then none else some [made]
  | none => none : Option (List Items)).toList

/-! ### Statements -/

/-- `one has`, `it holds that`, `we obtain`: `we have`. -/
def weHave (pre b : Items) : Step :=
  let r := after [ph!"one has", ph!"one gets", ph!"one obtains", ph!"one always has", ph!"we get", ph!"we obtain", ph!"we find",
    ph!"we conclude", ph!"we deduce", ph!"we always have", ph!"it holds", ph!"there holds", ph!"it follows", ph!"it is true"] b
  match r with
  | some r => [[pre ++ say (posOf b) ph!"we have" ++ r]]
  | none => []

def formulaNouns : List Codes := [w!"inequality", w!"inequalities", w!"identity", w!"identities", w!"equality", w!"equation",
  w!"equations", w!"relation", w!"relations", w!"estimate", w!"estimates", w!"bound", w!"bounds", w!"formula", w!"formulas",
  w!"condition", w!"conditions", w!"congruence"]

/-- `$φ$ holds`, `the inequality $φ$ is true`: `we have $φ$`, with what follows it. -/
def holdsStep (pre b : Items) : Step :=
  let b' := match b with
    | .wd t _ :: .wd n _ :: r => if t == w!"the" && formulaNouns.contains n then r else b
    | _ => b
  match b' with
  | .mt ts :: r =>
    if !isStatement ts then [] else
    match after [ph!"holds true", ph!"always holds", ph!"holds", ph!"is true", ph!"is valid", ph!"is satisfied", ph!"are valid", ph!"are satisfied"] r with
    | some r => if r.head?.any (·.isIn [w!"in", w!"on", w!"over", w!"at", w!"up", w!"modulo"]) then [] else
        [[pre ++ say (posOf b) ph!"we have" ++ [tidy (.mt ts)] ++ r]]
    | none => []
  | _ => []

/-- How a sentence says when the equality holds. -/
inductive EqKind where
  | iff | only | when

def equalityWords : List (List Codes × EqKind) :=
  [(ph!"if and only if", .iff), (ph!"iff", .iff), (ph!"exactly when", .iff), (ph!"precisely when", .iff), (ph!"exactly if", .iff),
   (ph!"precisely if", .iff), (ph!"exactly for", .iff), (ph!"precisely for", .iff), (ph!"only if", .only), (ph!"only when", .only),
   (ph!"only for", .only), (ph!"only at", .only), (ph!"if", .when), (ph!"when", .when), (ph!"whenever", .when), (ph!"for", .when), (ph!"at", .when)]

/-- The phrases with which a case of equality starts, in the sentence of its inequality. -/
def equalityLinks : List (List Codes) :=
  [ph!", with equality holding", ph!", with equality occurring", ph!", with equality", ph!"with equality", ph!", and equality holds",
   ph!"and equality holds", ph!", and the equality holds", ph!", where equality holds", ph!", where the equality holds",
   ph!", and equality occurs", ph!"and equality occurs", ph!", and equality is attained", ph!", and we have equality",
   ph!", and there is equality", ph!", equality holding", ph!", equality holds", ph!"; equality holds", ph!"; equality occurs",
   ph!"; moreover , equality holds"]

/-- The phrases with which the case of a strict inequality starts, `$L\le R$, with strict inequality if $B$`. -/
def strictLinks : List (List Codes) :=
  [ph!", with strict inequality", ph!"with strict inequality", ph!", and the inequality is strict", ph!"and the inequality is strict",
   ph!", where the inequality is strict"]

/-- The inequality `L\le R` that a statement consists of, with a binder or a condition after it, as
`L=R`, or as `L<R` (`strict`; `inequalityFront` reads the rest of the statement). -/
def equalityOf (is : Items) (strict : Bool := false) : Option Item := do
  let ts ← match (after [ph!"we have that", ph!"we have", ph!"the inequality"] is).getD is with
    | .mt ts :: _ => some ts
    | _ => none
  let b := bodyOf ts
  let (l, r, rr) ← splitTop isRelTok b
  if !(isLe r.tok || isGe r.tok) || hasTopRel rr || l.isEmpty || rr.isEmpty then none
  some (fm r.pos (l ++ [⟨.msym (if !strict then 61 else if isLe r.tok then 60 else 62), r.pos, true⟩] ++ rr))

/-- Links before a consequence of the statement in front of them. -/
def drawnLinks : List (List Codes) := [ph!", and hence", ph!", and therefore", ph!", and thus", ph!", and so", ph!", and consequently",
  ph!", hence", ph!", so that", ph!", so", ph!", therefore", ph!", thus", ph!"; hence", ph!"; therefore", ph!"; thus", ph!"; consequently",
  ph!"and hence", ph!"and therefore", ph!"and thus", ph!"and consequently"]

def consequences : List (List Codes) := drawnLinks ++ [ph!", and moreover", ph!", and furthermore", ph!", and in addition",
  ph!", and in particular", ph!", and in fact", ph!", in particular", ph!"; in particular", ph!"; moreover", ph!"; furthermore", ph!"; in fact",
  ph!", and conversely", ph!"; conversely", ph!", and", ph!";", ph!", while", ph!", whereas", ph!", but"]

def iffWords : List (List Codes) := [ph!"if and only if", ph!"iff", ph!"exactly when", ph!"precisely when", ph!"exactly if", ph!"precisely if", ph!"just when"]

/-- The first place where one of the links joins two clauses: the first clause, the link, the rest. -/
def cutClause (b : Items) : Option (Items × List Codes × Items) := do
  let at' (i : Nat) : Option (List Codes) := do
    -- (`either A, and hence B, or C`: `A` is no statement of its own)
    if has [w!"either"] (b.take i) && !has [w!"or"] (b.take i) then none
    let p ← consequences.find? (starts · (b.drop i))
    if startsClause (b.take i) && startsClause (dropComma (b.drop (i + p.length))) then some p else none
  let i ← (List.range b.length).find? fun i => i > 0 && (at' i).isSome
  let p ← at' i
  some (b.take i, p, dropComma (b.drop (i + p.length)))

/-- `If $x>1$, then $x^2>1$, a contradiction, so $x\le1$.`: the contradiction, and what follows from it as a sentence of its own. The condition is refuted, and what
stands behind the contradiction is not said under it. -/
def absurdStep (is : Items) : Step :=
  let drawn := drawnLinks ++ [ph!", that is"]
  -- (a comma, or a display, which has its comma inside)
  let commaAt (j : Nat) : Bool := match (is[j]? : Option Item) with
    | some (.mt ts) => ts.head?.any fun t => match t.tok with | .begin _ => true | _ => false
    | some i => i.key == [44]
    | none => false
  ((List.range is.length).findSome? fun i => do
    if !Grammar.contradictionEnds.any (fun ws => ws.length < i && starts ws (is.drop (i - ws.length)) && commaAt (i - ws.length - 1)) then none
    let link ← (consequences ++ drawn).find? (starts · (is.drop i))
    let r := dropComma (is.drop (i + link.length))
    -- (`…, a contradiction, and if $x\le1$, then …`: another case)
    if !startsClause r || r.head?.any (·.key == w!"if") then none
    some [is.take i, if drawn.contains link then say (posOf is) [w!"hence", [44]] ++ r else r] : Option (List Items)).toList

/-- `A and for every NP, B`, `A, for every NP we have B`: the quantifier phrase opens a statement of its own (`r`: the words after
`for every`), and is not one at the end of `A`. -/
def opensStatement (a r : Items) : Bool :=
  (a.getLast?).any (·.isIn [w!"and", w!"or", w!"but", w!"so", w!"that", w!"then", w!"hence", w!"thus", w!"therefore", w!"while", w!"whereas", w!"because",
    w!"since", [59]]) ||
  r.any (·.isIn [w!"we", w!"there", w!"it", w!"one"])

/-- The links that a statement can have inside (`A if B`, `A or B`): what follows it may then be about a part of it. -/
def sideLinks : List Codes := [w!"iff", w!"or", w!"if", w!"when", w!"whenever", w!"provided", w!"unless", w!"where"]

/-- What does not stand in a single statement: a comma, a semicolon, a link to another one. -/
def beyondOne : List Codes := [[44], [59], w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"then", w!"but", w!"implies", w!"imply"]

/-- What a clause can stand behind: a comma, or a word that joins it to the text before it. -/
def beforeClause : List Codes := [[44], w!"if", w!"then", w!"that", w!"and", w!"or", w!"when", w!"whenever", w!"iff", w!"only", w!"hence", w!"thus",
  w!"moreover", w!"since", w!"because", w!"therefore"]

/-- A statement with a binder at its end, `A for all $x\in X$`: the statement, and the binder with a comma. (Not `A for every $x\in X$ with $B$, or $C$`: `C` is an
alternative of the whole statement.) -/
def binderAtEnd (is : Items) : Option (Items × Items) := do
  let (x, _, y) ← cutLast [ph!"for all", ph!"for every", ph!"for each", ph!"for any"] is
  if opensStatement x y then none
  if (cut [ph!", or"] y).any fun (a, _, _) => !has [[44]] a then none
  if !y.any (·.isM) || (clausesOf y).length != 1 || has [w!"if", w!"iff", w!"when", w!"whenever", w!"then", w!"where", w!"unless", w!"provided"] y then none
  some (dropCommaEnd x, (is.drop x.length).map tidy ++ say (posOf y) ph!",")

/-- Two statements of one sentence, each behind the front. A binder at the end of one of them opens both, if both name what it binds. Not if `b`
speaks of an object that `a` introduces (`own`: unless `b` introduces it itself), and not if `stop`. -/
def eachBehind (c : Ctx) (pre a b : Items) (stop own : Bool) : Option (List Items) := do
  let known := c.avoid ++ lettersIn pre
  let shared (q x : Items) : Bool := (lettersIn x).any ((lettersIn q).filter (!known.contains ·)).contains
  let plain (x : Items) : Bool := !has (binderWords ++ [w!"if", w!"iff", w!"when", w!"whenever", w!"or", w!"unless"]) x
  let both : Option (Items × Items × Items) := match binderAtEnd a, binderAtEnd b with
    | some (a', q), none => if shared q b then some (q, a', b) else none
    | none, some (b', q) => if shared q a then some (q, a, b') else none
    | _, _ => none
  if let some (q, a', b') := both then
    return ← if plain a' && plain b' then some [pre ++ q ++ a', pre ++ q ++ b'] else none
  if stop then none
  let mine := if own then boundIn known b else []
  if (boundIn known a).any fun l => (lettersIn b).contains l && !mine.contains l then none
  some [pre ++ a, pre ++ b]

/-! ### Reasons and consequences

`Since $A$, $B$` states both, the reason first. A reason in words, without a formula that says something, asserts nothing: so the grammar reads
`since` (docs/writing.md, "Reasons, restatements and objects chosen in a proof"), and so these steps read the other words. -/

/-- Whether the words contain a formula that says something. -/
def factual (is : Items) : Bool := is.any fun i => match i with | .mt ts => isStatement ts | _ => false

/-- Whether the words are formulas that say something, `$x>0$, $y>0$, and $z>0$`. -/
def onlyFormulas (is : Items) : Bool := factual is && is.all fun i => match i with | .mt ts => isStatement ts | i => i.isIn [[44], w!"and"]

/-- Nouns before a formula that say what it is and nothing more. -/
def statementNouns : List (List Codes) := [ph!"the inequality", ph!"the inequalities", ph!"the equality", ph!"the equalities", ph!"the equation",
  ph!"the equations", ph!"the identity", ph!"the identities", ph!"the relation", ph!"the relations", ph!"the estimate", ph!"the condition",
  ph!"the conditions", ph!"the statement", ph!"the statements", ph!"the assumption", ph!"the hypothesis"]

/-- Words that open a statement after its reason, also without a comma: `since $x>0$ we have $B$`. -/
def statedWords : List (List Codes) := [ph!"we have", ph!"we also have", ph!"we then have", ph!"we must have", ph!"we get", ph!"we obtain", ph!"we find",
  ph!"we see", ph!"we conclude", ph!"we deduce", ph!"we infer", ph!"it follows", ph!"it holds", ph!"one has", ph!"one gets", ph!"one obtains",
  ph!"there is", ph!"there are", ph!"there exists", ph!"there exist"]

/-- The reason and the statement of `R, B` or `R we have B` (the words after `since`): at the comma before `we have`, `there is`, …, else at the only comma
between two clauses, else at `we have`, `there is`, … without a comma. -/
def reasonAhead (r : Items) : Option (Items × Items) :=
  let joint : List Codes := [w!"that", w!"and", w!"or", w!"but", w!"if", w!"then", w!"where", w!"which", w!"such", w!"with", w!"for", w!"whenever", w!"when",
    w!"unless", w!"because", w!"since", w!"as", w!"so", w!"hence", w!"thus", w!"of", w!"to", w!"in", w!"not", [44]]
  let whole (a : Items) : Bool := startsClause a && a.getLast?.any (!·.isIn joint) &&
    -- (`$x>0$, for every $y>0$`, `$x>0$, if $y>0$`: the phrase belongs to what follows)
    (cut [ph!", for", ph!", if", ph!", whenever", ph!", when", ph!", given"] a).isNone
  let bare : Option Nat := (List.range r.length).find? fun i => i > 0 && statedWords.any (starts · (r.drop i)) &&
    (r[i - 1]?).any (!·.isIn joint) && startsClause (r.take i)
  -- (`Since $0<1$, $A$, that is, $B$`: not the comma of `that is`)
  let restates (i : Nat) : Bool := 2 ≤ i && (r[i - 2]?).any (·.key == w!"that") && (r[i - 1]?).any (·.key == w!"is")
  let commas := (List.range (bare.getD r.length)).filter fun i => (r[i]?).any (·.key == [44]) && !restates i && whole (r.take i) &&
    startsClause (let b := r.drop (i + 1); (after [ph!"then"] b).getD b)
  let at' (i : Nat) : Items × Items := (r.take i, let b := r.drop (i + 1); (after [ph!"then"] b).getD b)
  match commas.find? (fun i => statedWords.any (starts · (r.drop (i + 1)))), commas with
  | some i, _ => some (at' i)
  | none, [i] => some (at' i)
  | none, [] => bare.map fun i => (r.take i, r.drop i)
  | none, _ => none

/-- `since R, B`, `B, since R`: the statements `R` and `B`, or `B` alone if the reason is in words. The reason at the end of the sentence is one
statement, and nothing follows it (`$A$, since $B$, and $C$`); a condition in the sentence may be one of the reason too (`$A$ if $B$, since $C$`). -/
def reasonStep (c : Ctx) (pre b : Items) : Step := (do
  match after [ph!"since"] b with
  | some r =>
    let (r, a) ← reasonAhead (dropComma r)
    if factual r then eachBehind c pre r a false true else some [pre ++ a]
  | none =>
    let (a, _, r) ← cut [ph!", since", ph!"since"] b
    if !startsClause a then none
    if factual r then
      if !startsClause r || !(onlyFormulas r || !has [[44], [59]] r) ||
        has [w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"since", w!"because", w!"so", w!"hence", w!"thus", w!"therefore", w!"then"] r then none
      (← eachBehind c pre a r (has sideLinks a) true).reverse
    else if r.length ≥ 2 && !has [[44], [59], w!"so", w!"hence", w!"thus", w!"therefore", w!"then", w!"since", w!"because"] r then some [pre ++ a]
    else none : Option (List Items)).toList

/-- Whether `as` gives a reason here. `As $n\to\infty$, …` says where a limit is taken, and `as $x$ increases` how a letter moves. -/
def asReason (r : Items) : Bool :=
  let r := r.takeWhile (·.key != [44])
  let arrows : List Tok := [.cmd w!"to", .cmd w!"rightarrow", .cmd w!"longrightarrow", .cmd w!"downarrow", .cmd w!"uparrow", .cmd w!"searrow", .cmd w!"nearrow"]
  startsClause r && !has [w!"varies", w!"vary", w!"increases", w!"increase", w!"decreases", w!"decrease", w!"tends", w!"tend", w!"goes", w!"go",
    w!"approaches", w!"approach", w!"ranges", w!"range", w!"runs", w!"run", w!"grows", w!"grow", w!"moves", w!"becomes", w!"gets", w!"passes"] r &&
    !r.any fun i => match i with | .mt ts => (bodyOf ts).any fun t => arrows.contains t.tok | _ => false

/-- `because R` and, where it gives a reason, `as R` are `since R`; so are `in view of`, `because of` and `due to` before formulas. Before words alone these
phrases assert nothing. -/
def becauseStep (pre b : Items) : Step := (do
  let of' : List (List Codes) := [ph!"because of", ph!"due to", ph!"thanks to", ph!"owing to", ph!"in view of", ph!"by virtue of", ph!"in light of"]
  let nouns (r : Items) : Items := (after statementNouns r).getD r
  let p := posOf b
  match after of' b with
  | some r =>
    let i ← r.findIdx? (·.key == [44])
    let a := r.drop (i + 1)
    if !startsClause a then none
    if onlyFormulas (nouns (r.take i)) then some [pre ++ say p ph!"since" ++ nouns (r.take i) ++ say p ph!"," ++ a]
    else if factual (r.take i) then none else some [pre ++ a]
  | none =>
    let front : Bool := match b with | .wd w _ :: r => w == w!"because" || (w == w!"as" && asReason r) | _ => false
    if front then return [pre ++ say p ph!"since" ++ b.drop 1]
    let (a, w, r) ← cut (of' ++ [ph!", because", ph!"because", ph!", as", ph!", which holds because", ph!", which holds since", ph!", which is true because",
      ph!", which is true since", ph!", which follows since", ph!", which follows because"]) b
    behind a w r : Option (List Items)).toList
where
  behind (a : Items) (w : List Codes) (r : Items) : Option (List Items) :=
    let a := dropCommaEnd a
    let p := posOf r
    if !startsClause a then none else
    if w == ph!", as" then (if asReason r then some [pre ++ a ++ say p ph!", since" ++ r] else none) else
    if w.getLast? == some w!"of" || w.getLast? == some w!"to" then
      let r := (after statementNouns r).getD r
      if onlyFormulas r then some [pre ++ a ++ say p ph!", since" ++ r]
      else if factual r || r.isEmpty || has [[44], [59], w!"so", w!"hence", w!"thus", w!"therefore", w!"then"] r then none else some [pre ++ a]
    else some [pre ++ a ++ say p ph!", since" ++ r]

/-- A sentence without the words in front of its statement that say nothing of it, and what stands there: `Clearly,`, `Hence we have`, `Note that`, `By continuity,`, and the reason
of `Since $R$, $A$`. Behind them, the words of `$A$` can be grouped in as many ways as in `Then $A$.` -/
def frontAndStatement (is : Items) : Items × Items :=
  let has' : List (List Codes) := [ph!"we have that", ph!"we also have that", ph!"one has that", ph!"it holds that", ph!"it is true that"] ++ statedWords.filter fun w => w.head? != some w!"there"
  let causes : List (List Codes) := [ph!"by", ph!"using", ph!"applying", ph!"combining", ph!"from", ph!"in view of", ph!"because of", ph!"due to", ph!"thanks to", ph!"owing to",
    ph!"in light of", ph!"with the help of", ph!"as a consequence of"]
  -- (`By continuity, $A$`, `Using $x>0$, $y>0$, and $z>0$, we have $A$`; not `By a prime we mean …`)
  let caused (r : Items) : Option Items := do
    let commas := (List.range r.length).filter fun i => (r[i]?).any (·.key == [44]) && startsClause (r.drop (i + 1))
    -- (`By continuity, either there is no $x$ with $A$ or $B$`: not at `there is`)
    let opens : List (List Codes) := statedWords ++ [ph!"for", ph!"if", ph!"every", ph!"each", ph!"all", ph!"no", ph!"either", ph!"both", ph!"neither", ph!"at least", ph!"at most",
      ph!"exactly", ph!"whenever"]
    -- (`From $x>1$ we get $A$`, `By continuity we have $A$`)
    let bare := (List.range r.length).find? fun i => i > 0 && statedWords.any (starts · (r.drop i)) && startsClause (r.drop i)
    match commas.find? (fun i => opens.any (starts · (r.drop (i + 1)))), bare with
    | some i, some j => some (if j < i then r.drop j else r.drop (i + 1))
    | some i, none => some (r.drop (i + 1))
    | none, some j => some (r.drop j)
    | none, none => commas.head?.map fun i => r.drop (i + 1)
  let one (is : Items) : Option Items :=
    ((after [ph!"then"] is).map dropComma).orElse fun _ => (afterOpening is).orElse fun _ => ((after has' is).filter startsClause).orElse fun _ => match is with
      | .wd w _ :: r =>
        if w == w!"since" || w == w!"because" || (w == w!"as" && asReason r) then (reasonAhead (dropComma r)).map (·.2)
        else (after causes is).bind caused
      | _ => none
  let rec go : Nat → Items → Items
    | 0, is => is
    | f + 1, is => match one is with
      | some r => if r.length < is.length && !r.isEmpty then go f r else is
      | none => is
  let r := go 8 is
  (is.take (is.length - r.length), r)

/-- `Then $A$.` of `Moreover, $A$.` and `Since $R$, we have $A$.` (`frontAndStatement`). None where the sentence has no such words, or says `Then $A$.` itself. -/
def withoutFront (toks : List PTok) : Option (List PTok) :=
  let body := sentenceBody toks
  let is := items body
  let (pre, r) := frontAndStatement is
  if pre.isEmpty || (pre.map (·.key)).all [w!"then", [44]].contains then none else
    some (flat (say (posOf is) ph!"then" ++ r) ++ toks.drop body.length)

/-- `Since $R$, we have $A$.`, `By continuity, $A$.`, `From $R$ we get $A$.`: what the reason in front of the statement claims, `Then $R$.` (none where no formula in it says something), and the
sentence without the reason, `Then $A$.` None for a sentence without such words. -/
def reasonInFront (toks : List PTok) : Option (Option (List PTok) × List PTok) := do
  let body := sentenceBody toks
  let is := items body
  let (pre, r) := frontAndStatement is
  let causes : List (List Codes) := [ph!"as a consequence of", ph!"because of", ph!"in view of", ph!"in light of", ph!"with the help of", ph!"due to", ph!"thanks to", ph!"owing to",
    ph!"since", ph!"because", ph!"as", ph!"by", ph!"using", ph!"applying", ph!"combining", ph!"from"]
  let (_, _, why) ← cut causes pre
  let why := match (List.range why.length).find? fun i => statedWords.any (starts · (why.drop i)) with | some i => why.take i | none => why
  let why := (why.reverse.dropWhile (·.key == [44])).reverse
  let sentence (x : Items) : List PTok := flat (say (posOf is) ph!"then" ++ x) ++ toks.drop body.length
  some (if factual why then some (sentence why) else none, sentence r)

/-- `Then $A$.` of a sentence whose first words `frontAndStatement` does not know, with these words: up to the first comma (`For this reason, $A$`), and up to the first `that`
(`A direct computation shows that $A$`). Whether they say something of `$A$` is for the forms of the grammar to decide. Only for a statement whose words can be grouped. -/
def wordsInFront (toks : List PTok) : List (Items × List PTok) :=
  let body := sentenceBody toks
  let is := items body
  -- (words that say something of the statement: `For the converse,`, `That is,`, `Otherwise,`, `In this case,`, `Recall that`)
  let telling (a : Items) : Bool := starts ph!"that is" a || has [w!"converse", w!"conversely", w!"reverse", w!"opposite", w!"otherwise", w!"instead", w!"case", w!"cases", w!"words", w!"recall", w!"remember",
    w!"namely", w!"equivalently", w!"contrary", w!"contradiction", w!"absurd", w!"general", w!"direction", w!"implication", w!"inclusion"] a
  let behind (k : Nat) : Option (Items × List PTok) :=
    let r := is.drop (k + 1)
    if k == 0 || telling (is.take (k + 1)) || !startsClause r || !has [w!"and", w!"or", w!"either", w!"neither", w!"if", w!"iff", w!"whenever", w!"when", w!"unless", w!"for", w!"with", w!"there", w!"no", [44]] r then none
    else some (is.take (k + 1), flat (say (posOf is) ph!"then" ++ r) ++ toks.drop body.length)
  let opens : List Codes := [w!"then", w!"if", w!"let", w!"suppose", w!"assume", w!"given", w!"every", w!"each", w!"all", w!"any", w!"no", w!"there", w!"when", w!"whenever", w!"since",
    w!"because", w!"either", w!"neither"]
  match is with
  | .wd w _ :: r =>
    if opens.contains w || (w == w!"for" && r.head?.any fun i => i.isM || i.isIn [w!"every", w!"each", w!"all", w!"any", w!"some", w!"no"]) then [] else
      ((is.findIdx? (·.key == [44])).bind behind).toList ++ ((is.findIdx? (·.key == w!"that")).bind behind).toList
  | _ => []

/-- The finding about a statement whose words `Compose` groups, behind a reason that is not read as a sentence. -/
def unclearBehindReason : Codes :=
  w!"what stands behind this reason is made of several statements, and is read only where the reason is a sentence of its own: say the reason in a sentence before this one"

/-- A statement about every object of a kind with a comma behind the range, `Then for every real number $x$, $A$`: from `For every real number $x$ we have $A$`, `Given a real number $x$, we have $A$`
and `Every real number $x$ satisfies $A$`, whose words can be grouped in as many ways. None for other sentences. -/
def commaFront (toks : List PTok) : Option (List PTok) := do
  let body := sentenceBody toks
  let is := items body
  let (_, r) := frontAndStatement is
  let p := posOf is
  let having : List (List Codes) := [ph!"we have that", ph!"we also have that", ph!"one has that", ph!"it holds that", ph!"it is true that"] ++ statedWords.filter fun w => w.head? != some w!"there"
  let existing : List (List Codes) := [ph!"there is", ph!"there are", ph!"there exists", ph!"there exist"]
  let bare (b : Items) : Items := (after having b).getD b
  let made (range b : Items) : Option (List PTok) :=
    if !range.any (·.isM) || range.any (·.isIn [w!"if", w!"iff", w!"when", w!"whenever", w!"then"]) || !startsClause b then none else
    -- (`we have` says that the first formula is a statement: `For every $x\in A$ we have $x>0$, $x+1>0$ and $x+2>0$.`)
    some (flat (say p ph!"then for" ++ range ++ say p ph!"," ++ (if b.head?.any (·.isM) then say p ph!"we have" else []) ++ b) ++ toks.drop body.length)
  match r with
  | .wd w t :: rest =>
    let comma : Option Nat := frontEnd rest
    let words : Option Nat := (List.range rest.length).find? fun i => i > 0 && (having ++ existing).any (starts · (rest.drop i))
    if w == w!"for" then
      match comma, words with
      | some j, some i => if i < j then made (rest.take i) (bare (rest.drop i)) else if having.any (starts · (rest.drop (j + 1))) then made (rest.take j) (bare (rest.drop (j + 1))) else none
      | none, some i => made (rest.take i) (bare (rest.drop i))
      | _, none => none
    else if w == w!"given" then
      let i ← match comma, words with
        | some j, some i => some (min i j)
        | some j, none => some j
        | none, i => i
      let range := rest.take i
      let range := match range with
        | .wd d u :: more => if [w!"a", w!"an", w!"some", w!"one"].contains d then say u.pos ph!"every" ++ more else
            if [w!"any", w!"every", w!"each", w!"all", w!"two", w!"three", w!"the"].contains d then range else say u.pos ph!"all" ++ range
        | _ => range
      made range (bare (dropComma (rest.drop i)))
    else if [w!"every", w!"each", w!"any", w!"all"].contains w then
      let i ← (List.range rest.length).find? fun i => (rest[i]?).any (·.isIn [w!"satisfies", w!"satisfy", w!"fulfills", w!"fulfils", w!"fulfill", w!"fulfil"])
      if !(rest[i + 1]?).any (·.isM) then none else made (.wd w t :: rest.take i) (rest.drop (i + 1))
    else none
  | _ => none

/-- `From $R$ we get $B$`, `it follows from $R$ that $B$`: `since $R$, $B$`. The reason is given by formulas, or by a clause after `the fact that`. -/
def fromStep (pre b : Items) : Step := (do
  let p := posOf b
  let reason (r : Items) : Option Items := match after [ph!"the fact that"] r with
    | some r => if startsClause r then some r else none
    | none => let r := (after statementNouns r).getD r; if onlyFormulas r then some r else none
  match after [ph!"it follows from", ph!"it now follows from", ph!"it then follows from"] b with
  | some r =>
    let (a, _, x) ← cutLast [ph!"that"] r
    if !startsClause x then none
    some [pre ++ say p ph!"since" ++ (← reason a) ++ say p ph!"," ++ x]
  | none =>
    let r ← after [ph!"from"] b
    let i ← (List.range r.length).find? fun i => i > 0 && statedWords.any (starts · (r.drop i))
    some [pre ++ say p ph!"since" ++ (← reason (dropCommaEnd (r.take i))) ++ say p ph!"," ++ r.drop i] : Option (List Items)).toList

/-- `$A$, which implies that $B$`, `$A$, implying that $B$`, `$A$, and this shows that $B$`, `$A$, which is equivalent to $B$`: `$A$, and hence $B$`. -/
def whichStep (pre b : Items) : Step := (do
  let doing : List Codes := [w!"implying", w!"showing", w!"proving", w!"giving", w!"yielding", w!"establishing", w!"meaning"]
  let rest (x : Items) : Option Items :=
    (after [ph!", which", ph!", and this", ph!"and this", ph!"; this"] x).bind (fun y =>
      let y := (after insideAdverbs y).getD y
      (impliesWords.findSome? fun v => afterVerb [v] y) <|> afterVerb ph!"is equivalent to" y) <|>
    (after [ph!","] x).bind (fun y =>
      let y := (after [ph!"thus", ph!"hence", ph!"therefore", ph!"thereby", ph!"so"] y).getD y
      doing.findSome? fun v => afterVerb [v] y)
  let i ← (List.range b.length).find? fun i => i > 0 && startsClause (b.take i) && (rest (b.drop i)).any startsClause
  let r ← rest (b.drop i)
  some [pre ++ b.take i ++ say (posOf r) ph!", and hence" ++ r] : Option (List Items)).toList

/-- `$A$ is equivalent to $B$`, `the conditions $A$ and $B$ are equivalent`, between formulas that say something: `$A$ if and only if $B$`. The noun before such a
formula says nothing (`the condition $A$ implies that $B$`). So `$A$, or equivalently, $B$` states both. -/
def equivalentTo (c : Ctx) (pre b : Items) : Step := (do
  let p := posOf b
  let nouns (r : Items) : Items := (after statementNouns r).getD r
  let says (i : Item) : Bool := match i with | .mt ts => isStatement ts | _ => false
  match nouns b with
  | x :: r =>
    if !says x then none else
    match after [ph!"is equivalent to"] r, r with
    | some r', _ => match nouns r' with
      | y :: r'' => if says y then some [pre ++ [tidy x] ++ say p ph!"if and only if" ++ (y :: r'')] else none
      | [] => none
    | none, a :: y :: r' =>
      if a.key == w!"and" && says y && r'.map (·.key) == ph!"are equivalent" then some [pre ++ [tidy x] ++ say p ph!"if and only if" ++ [y]]
      else if (nouns b).length < b.length && a.key == w!"implies" then some [pre ++ nouns b] else none
    | none, _ => none
  | [] => none : Option (List Items)).toList ++ (do
  let (a, _, r) ← cut [ph!", or equivalently ,", ph!", or , equivalently ,", ph!", or equivalently", ph!"or , equivalently ,", ph!"or equivalently ,",
    ph!", equivalently ,", ph!"; equivalently ,"] b
  if !startsClause a || !startsClause r then none
  eachBehind c pre a r (has sideLinks a) false : Option (List Items)).toList

/-- `A and every $y\in B$ is negative`, `A and for every $x\in X$ we have B`, `A and there is $x\in X$ with B`, `every $x\in A$ is positive
and $n$ is even`, without a comma before the `and`: two statements, each behind the front, as in `consequenceStep`. Not if the second
one names what the first one binds. -/
def quantifiedClauseStep (c : Ctx) (pre b : Items) : Step :=
  let opens : List (List Codes) := [ph!"for every", ph!"for all", ph!"for each", ph!"for any", ph!"every", ph!"each", ph!"no", ph!"all", ph!"there is",
    ph!"there are", ph!"there exists", ph!"there exist"]
  let closed : List (List Codes) := [ph!"every", ph!"each", ph!"no", ph!"all"]
  let others := [w!"if", w!"iff", w!"or", w!"when", w!"whenever", w!"provided", w!"unless", w!"where", w!"both", w!"either", w!"neither", w!"then", [59]]
  ((List.range b.length).findSome? fun i => do
    let r ← after [ph!"and"] (b.drop i)
    let a := b.take i
    if a.isEmpty || (a.getLast?).any (·.key == [44]) || !startsClause a || !startsClause r || has others a || has others r then none
    -- (`every $x\in A$ satisfies $x>0$ and $n>3$`: a formula after a formula is one more object of the verb)
    let formulas : Bool := (a.getLast?).any (·.isM) && (match r.head? with | some (.mt ts) => isStatement ts | _ => false)
    if !(opens.any (starts · r) || (closed.any (starts · a) && !formulas)) then none
    if (boundIn (c.avoid ++ lettersIn pre) a).any (lettersIn r).contains then none
    some [pre ++ a, pre ++ r] : Option (List Items)).toList

def conditionWords : List (List Codes) := [ph!"whenever", ph!"when", ph!"provided that", ph!"provided", ph!"as long as", ph!"so long as", ph!"as soon as",
  ph!"assuming that", ph!"assuming", ph!"given that", ph!"in case", ph!"once", ph!"if"]

/-- The condition `r` at the end of a statement, and what stands behind it: `A if B, and C` (`, but C`, `, while C`) states `C` as well. A list is one condition,
`A if $B_1$, $B_2$, and $B_3$`. `none`: does the condition go on? `A if B, or C`, `A if B but C`; `comma`: `A, if B, and C`. -/
def behindCondition (comma : Bool) (r : Items) : Option (Items × Items) :=
  let i := r.findIdx (·.key == [44])
  let x := r.take i
  let next (ws : List Codes) : Option Items := match r.drop (i + 1) with
    | w :: y => if w.isIn ws && startsClause y then some y else none
    | [] => none
  if (next [w!"or"]).isSome || (cut [ph!"but"] x).any fun z => startsClause z.2.2 then none else
  match next [w!"and", w!"but", w!"while", w!"whereas"] with
  | some y => if comma then none else some (x, y)
  | none => some (r, [])

/-- `A whenever B`: `If B, then A`. Not for a letter that `A` binds, and not beside another `if`. What stands behind the condition is a sentence of its own
(`behindCondition`), but not in a definition: `$f$ is called good if B, and C`. -/
def conditionStep (c : Ctx) (pre b : Items) : Step := (do
  let (a, _, r) ← cut conditionWords b
  if endsEven a || (a.getLast?).any (·.isIn [w!"only", w!"not", w!"exactly", w!"precisely", w!"and", w!"except"]) then none
  -- (`A, and hence B if C`: `C` may be a condition of `B` alone; with a comma, `A, and hence B, if C`, it is one of both)
  if (cutClause a).isSome && !(a.getLast?).any (·.key == [44]) then none
  let comma : Bool := (a.getLast?).any (·.key == [44])
  let a := dropCommaEnd a
  if !startsClause a || !startsClause r || has [w!"if", w!"iff", w!"then", w!"only", w!"otherwise", w!"when", w!"whenever", w!"unless", [59]] r then none
  -- (`A if B, so C`: `C` is no part of the condition)
  if (cut drawnLinks r).isSome then none
  -- (`A and B if C`: `C` may be a condition of `B` alone; so may it in `A, with B if C`)
  if (clausesOf a).length != 1 || has [w!"equality", w!"or", w!"iff"] a || (cut [ph!", with"] a).isSome then none
  let (r, more) ← if has [w!"called", w!"call", w!"say", w!"said"] (pre ++ a) then some (r, []) else behindCondition comma r
  let known := c.avoid ++ lettersIn pre
  if (boundIn known a).any (lettersIn (r ++ more)).contains || (boundIn known r).any (lettersIn (a ++ more)).contains then none
  let pre' ← addCond pre r
  some ([pre' ++ a.map tidy] ++ if more.isEmpty then [] else [pre ++ more]) : Option (List Items)).toList

/-- `If $n$ is an integer such that $n^2$ is even, then …` about an `n` in force: `If $n$ is an integer and $n^2$ is even, then …`. (Where `n` is a new letter, the words are those of a
`Let`.) -/
def knownSuchThat (c : Ctx) (is : Items) : Step := (do
  let k ← (is.take 4).findIdx? (·.isIn [w!"if"])
  let .mt ts :: v :: np := is.drop (k + 1) | none
  let some [n] := singles ts | none
  if !c.avoid.contains n || !v.isIn [w!"is"] || !np.head?.any (·.isIn [w!"a", w!"an"]) then none
  let (noun, _, r) ← cut [ph!"such that", ph!"so that"] np
  let i ← r.findIdx? (·.isIn [w!"then"])
  let cond := dropCommaEnd (r.take i)
  if noun.any (·.isM) || !startsClause cond || has [[44], [59], w!"or", w!"if", w!"iff", w!"unless", w!"when", w!"whenever", w!"provided", w!"for", w!"there", w!"some", w!"every", w!"all",
      w!"any", w!"no"] cond then none
  some [is.take (k + 3) ++ noun ++ say (posOf r) ph!"and" ++ r] : Option (List Items)).toList

def assumptionWords : List (List Codes) := [ph!"suppose that", ph!"assume that", ph!"we suppose that", ph!"we assume that", ph!"suppose", ph!"assume"]

/-- The front of a statement or of an assumption (`Suppose that`), and what is stated. -/
def leadOf (is : Items) : Items × Items × Bool := match after assumptionWords is with
  | some r => (is.take (is.length - r.length), r, true)
  | none => let (pre, b) := front (is.length + 1) is; (pre, b, false)

/-- The statements that `both` or `hold` joins: `both $a>0$ and $n$ is even`, `$a>0$ and $b>0$ hold`, `the inequalities $a>0$, $b>0$, and $c>0$
hold`. What the sentence says after them is said of all. -/
def jointStatements (a : Items) : Option (List Items) :=
  let a := (after [ph!"we have"] a).getD a
  (do
    let (x, _, r) ← cutLast [ph!"hold true", ph!"hold", ph!"are true", ph!"are satisfied", ph!"are valid"] a
    if !r.isEmpty then none
    let x := if (x.getLast?).any (·.isIn [w!"all", w!"both"]) then x.dropLast else x
    let x := match x with | .wd t _ :: .wd n _ :: r => if t == w!"the" && formulaNouns.contains n then r else x | _ => x
    let x := (after [ph!"both"] x).getD x
    if !has [w!"and"] x || !x.all (fun i => i.isM || i.key == [44] || i.key == w!"and") then none
    let fs := x.filter (·.isM)
    if fs.length ≥ 2 && fs.all (fun i => match i with | .mt ts => isStatement ts | _ => false) then some (fs.map ([·])) else none) <|> (do
    let x ← after [ph!"both"] a
    let (p, _, q) ← cut [ph!"and"] x
    if !startsClause p || !startsClause q || has [w!"and", [44]] p || (clausesOf q).length != 1 then none
    some [p, q])

/-- `A and B hold if C`, `both A and B for all $x\in X$`: what stands after the statements is said of both. It is put first (`If C, then A and B`), so
that no reading takes it for a condition of the last statement alone. In an assumption each of them gets the condition (`Suppose that A whenever C and
that B whenever C`). -/
def jointly (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  if !has [w!"both", w!"hold", w!"true", w!"satisfied", w!"valid"] is then toks else
  let (pre, b, assumed) := leadOf is
  -- (`$A$ and $B$ hold if and only if $C$, where $x$ is a real number`)
  let (b, said) : Items × Items := match cutLast [ph!", where"] b with
    | some (x, _, y) => if has [w!"is", w!"are"] y then (x, b.drop x.length) else (b, [])
    | none => (b, [])
  let binders : List (List Codes) := [ph!"for all", ph!"for every", ph!"for each", ph!"for any", ph!"for"]
  let out : Option Items := do
    let (a, w, r) ← cut (iffWords ++ [ph!"only if", ph!"unless"] ++ conditionWords ++ binders) b
    let ss ← jointStatements (dropCommaEnd a)
    if !r.any (·.isM) || has [[44], [59], w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"then"] r then none
    let pos := posOf r
    let join (link : Items) (xs : List Items) : Items := (xs.intersperse link).flatten
    let both := join (say pos ph!"and") ss
    -- (`$A$ and $B$ hold if and only if $C$ or $D$`: `closedGroups`)
    if iffWords.contains w then (if (clausesOf r).length == 1 && !has [w!"or"] r then some (pre ++ r ++ say pos ph!"if and only if" ++ both) else none)
    else if assumed && !binders.contains w then
      if w == ph!"only if" || w == ph!"unless" then none else
      some (pre ++ join (say pos ph!"and that") (ss.map fun s => s ++ say pos ph!"whenever" ++ r))
    else if w == ph!"only if" then (addCond pre both).map (· ++ r)
    else if w == ph!"unless" then some (pre ++ both ++ say pos ph!", unless" ++ r)
    else if binders.contains w then some (pre ++ say pos w ++ r ++ say pos ph!"," ++ both)
    else (addCond pre r).map (· ++ both)
  match out with
  | some s => flat (s ++ said) ++ toks.drop body.length
  | none => toks

/-! ### The verb behind a list of statements

The forms of the grammar leave out `holds` behind a formula. It closes the list before it, and what stands behind it is a statement of its own. -/

/-- `exactly one of $A$, $B$ and $C$ holds`, `none of the inequalities $A$ and $B$ holds`: the words up to the last statement that is counted, and what
stands behind the verb. -/
def countedList (is : Items) : Option (Items × Items) := do
  let r ← after [ph!"exactly one of", ph!"at least one of", ph!"at most one of", ph!"none of", ph!"each of", ph!"neither of"] is
  let ws := r.takeWhile fun i => !i.isM && !i.isIn ([[44], [58], [59], w!"and", w!"or"] ++ verbWords)
  let l := (r.drop ws.length).takeWhile fun i => i.isM || i.isIn [[44], w!"and", w!"or"]
  let ss := l.filter (·.isM)
  if ws.length > 3 || ss.length < 2 || !(l.getLast?).any (·.isM) || !ss.all (fun i => match i with | .mt ts => isStatement ts | _ => false) then none
  let r := r.drop (ws.length + l.length)
  let rest ← after [ph!"holds true", ph!"holds", ph!"is true", ph!"is satisfied", ph!"is valid", ph!"hold true", ph!"hold", ph!"are true", ph!"are satisfied",
    ph!"are valid"] r
  some (is.take (is.length - r.length), rest)

/-- The statements of `$A$, $B$ and $C$ hold`, or of `$A$ or $B$ holds` (`w`), and the pieces before them. `acc`: the pieces before the verb, the last one first;
`goes`: `then` stands behind the verb, so that a condition in front of it may be a part of the list. -/
def heldGroup (w : Codes) (goes : Bool) (acc : Items) : Option (List (List PTok) × Items) :=
  let stated (i : Item) : Option (List PTok) := match i with | .mt ts => if isStatement ts then some ts else none | _ => none
  -- (`for every $x\in A$, $A$ and $B$ hold`, `if $c>0$, $A$ and $B$ hold`: the formula before the comma is none of the list)
  let opens (before : Items) : Bool := match before.head? with
    | none => true
    | some i => i.isIn [[44], w!"then", w!"that", w!"have", w!"both", w!"either", w!"and", w!"or", w!"but", w!"so", w!"hence", w!"thus", w!"therefore", w!"iff"] ||
        (goes && i.isIn [w!"if", w!"when", w!"whenever"])
  let rec more : Nat → List (List PTok) → Items → List (List PTok) × Items
    | f + 1, l, c :: i :: r => match stated i with
      | some ts => if c.key == [44] && opens r then more f (ts :: l) r else (l, c :: i :: r)
      | none => (l, c :: i :: r)
    | _, l, r => (l, r)
  match acc with
  | i :: a :: r => do
    if a.key != w then none
    let ts ← stated i
    match dropComma r with
    | j :: r => (stated j).map fun us => more acc.length [us, ts] r
    | [] => none
  | _ => none

/-- `$A$ or $B$ and $C$ hold`: the words do not say which of the formulas in front of the verb belong together. -/
def heldMixture (is : Items) : Bool :=
  let l := is.takeWhile fun i => i.isM || i.isIn [[44], w!"and", w!"or"]
  let bare (w : Codes) : Bool := (l.zip (l.drop 1)).any fun (a, b) => b.key == w && a.key != [44]
  l.all (fun i => match i with | .mt ts => isStatement ts | _ => true) && bare w!"and" && bare w!"or" &&
    (after [ph!"hold", ph!"both hold", ph!"all hold", ph!"are true", ph!"are both true", ph!"are satisfied", ph!"are valid"] (is.drop l.length)).isSome

/-- A sentence with what the verb behind a list closes, for the forms of the grammar: `exactly one of $A$, $B$ and $C$ is true and $D$` for `… holds and $D$`,
`$(A)\land(B)$ or $C$` for `$A$ and $B$ hold or $C$`, and `$(A)\lor(B)$ if and only if $C$` for `$A$ or $B$ holds if and only if $C$`. -/
def closedGroups (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  if !has [w!"hold", w!"holds", w!"true", w!"satisfied", w!"valid"] is then toks else
  let one (sign : Codes) (ss : List (List PTok)) (pos : Nat) : Item :=
    let t (k : Tok) : PTok := ⟨k, pos, true⟩
    fm pos ((ss.map fun s => [t (.msym 40)] ++ bodyOf s ++ [t (.msym 41)]).intersperse [t (.cmd sign)]).flatten
  let links : List Codes := [w!"iff", w!"only", w!"implies", w!"imply"]
  let conditions : List Codes := [w!"if", w!"when", w!"whenever", w!"unless", w!"provided"]
  let rec go : Nat → Items → Items → Items
    | 0, acc, is => acc.reverse ++ is
    | _ + 1, acc, [] => acc.reverse
    | f + 1, acc, i :: rest =>
      let is := i :: rest
      let on : Unit → Items := fun _ => go f (i :: acc) rest
      match countedList is with
      | some (b, r) => if r.isEmpty then on () else go f ((b ++ say i.pos ph!"is true").reverse ++ acc) r
      | none =>
      match after [ph!"both hold", ph!"all hold", ph!"hold true", ph!"hold", ph!"are both true", ph!"are true", ph!"are satisfied", ph!"are valid"] is with
      | some r => match heldGroup w!"and" (has [w!"then"] r) acc with
        | some (ss, before) =>
          let both : Bool := before.head?.any (·.key == w!"both")
          let front := if both then before.drop 1 else before
          -- (`$A$ or $B$, and $C$ hold`, `$A$ or $B$, $C$, and $D$ hold`: `$A$ or $B$` is the first of the statements that hold)
          if before.head?.any (·.key == w!"or") && !(before.drop 1).head?.any (·.key == [44]) && has [[44]] (acc.take (acc.length - before.length)) then on () else
          -- (what stands behind `$A$ and $B$ hold` is said of both, `jointly`)
          if has (w!"or" :: links) (front ++ r) || (both && has (w!"for" :: conditions) r) then go f (one w!"land" ss i.pos :: front) r
          else if both then go f (i :: acc.take (acc.length - before.length) ++ front) rest
          else on ()
        | none => on ()
      | none =>
      match after [ph!"holds true", ph!"holds", ph!"is true", ph!"is satisfied", ph!"is valid"] is with
      | some r => match heldGroup w!"or" (has [w!"then"] r) acc with
        | some (ss, before) =>
          -- (`$C$ and $A$ or $B$ holds` has two groupings)
          let joined : Bool := before.head?.any (·.key == w!"and") && !(before.drop 1).head?.any (·.key == [44])
          let front := if before.head?.any (·.key == w!"either") then before.drop 1 else before
          if !joined && has (w!"and" :: links ++ conditions) (front ++ r) then go f (one w!"lor" ss i.pos :: front) r else on ()
        | none => on ()
      | none => on ()
  let s := go (is.length + 1) [] is
  flat s ++ toks.drop body.length

/-- What stands after each `and` and `or`. -/
def afterJoins : Items → List Items
  | [] => []
  | i :: rest => (if i.isIn [w!"and", w!"or"] then [rest] else []) ++ afterJoins rest

/-- Whether an `and` without a comma before it joins statements at the end of `a`: a condition after `a` may be one of the last statement alone. -/
def joinedByAnd (a : Items) : Bool := match cutLast [ph!"and"] a with
  | some (p, _, q) => !(p.getLast?).any (·.key == [44]) && startsClause p && startsClause q && (clausesOf a).length ≥ 2
  | none => false

/-- `Suppose that $A$ and $B$ for $x>0$.`: the range may be one of the last statement alone. -/
def joinedBeforeRange (toks : List PTok) : Bool :=
  let (_, b, _) := leadOf (items (sentenceBody toks))
  match cut [ph!"for", ph!"whenever"] b with
  | some (a, _, _) => joinedByAnd a
  | none => false

/-- A finding about the grouping of a sentence, and the sentences that the author would write instead. Where one of these is not read, the grouping
is not what stops the sentence, and nothing is said about it. -/
structure Unclear where
  msg : Codes
  parts : List (List PTok)

/-- `A` and `B if C`, of the sentence `b` that starts with `A and B`, `a`; `pre`: the front of the sentence. -/
def apart (pre a b : Items) : List (List PTok) := match cutLast [ph!"and"] a with
  | some (p, _, _) => [pre ++ p, pre ++ b.drop (p.length + 1)].map fun is => flat is ++ [period (posOf is)]
  | none => []

/-! The findings about a link behind two statements, here and in `Leanify/Compose.lean`. -/

def unclearCond : Codes :=
  w!"the condition at the end may be one of the last statement alone or of both: put it first (If $C$, then $A$ and $B$), or put a comma before `and` ($A$, and $B$ if $C$)"
def unclearOnly : Codes :=
  w!"`only if` at the end may be about the last statement alone or about both: put the statements first (If $A$ and $B$, then $C$), or put a comma before `and` ($A$, and $B$ only if $C$)"
def unclearIff : Codes :=
  w!"the equivalence may be about the last statement alone or about both: write that both hold ($A$ and $B$ hold if and only if $C$), or put a comma before `and` ($A$, and $B$ if and only if $C$)"

/-- The finding about `A and B if C`, where nothing shows whether `C` is a condition of `B` alone or of both; so for `unless`, `only if` and a
range of letters that are bound already (`A and B for $x\ne0$`; a new letter, `for $k\ge1$`, is one of every statement about it; `A for $x>0$ and B for
$x<0$` has a range for each). `avoid`: the bound letters. -/
def unclearCondition (avoid : List Codes) (toks : List PTok) : Option Unclear := do
  let is := items (sentenceBody toks)
  if !has [w!"and"] is then none
  let (pre, b, _) := leadOf is
  match cut [ph!"only if"] b with
  | some (a, _, r) =>
    if joinedByAnd a && startsClause r then
      some ⟨unclearOnly, apart pre a b⟩
    else none
  | none =>
  let a ← match cut (conditionWords ++ [ph!"unless"]) b with
    | some (a, _, r) =>
      if endsEven a || (a.getLast?).any (·.isIn [[44], w!"not", w!"exactly", w!"precisely", w!"and", w!"except"]) || !startsClause r then none else some a
    | none => match cutLast [ph!"for"] b with
      | some (a, _, [.mt ts]) =>
        let ranged : Bool := (cutLast [ph!"and"] a).any fun x => (cut (ph!"for" :: ph!"unless" :: conditionWords) x.1).any fun y => y.2.2.any (·.isM)
        if !ranged && isStatement ts && !(letters ts).isEmpty && (letters ts).all (avoid ++ lettersIn pre).contains then some a else none
      | _ => none
  if has [w!"equality"] a then
    let a' := (cut equalityLinks a).map (·.1) |>.getD a
    if joinedByAnd a' then
      some ⟨w!"the equality may be that of the last inequality alone or of both: say it in a sentence for each of them", apart pre a' b⟩
    else none
  else if joinedByAnd a then
    some ⟨unclearCond, apart pre a b⟩
  else none

/-- The finding about `A and B if and only if C` in a sentence without a reading: the equivalence may be one of `B` alone or of both. -/
def unclearEquivalence (toks : List PTok) : Option Unclear := do
  let (pre, b, _) := leadOf (items (sentenceBody toks))
  let (a, _, r) ← cut iffWords b
  if joinedByAnd a && startsClause r then
    some ⟨unclearIff, apart pre a b⟩
  else none

/-! ### Restatements

`, that is,` says what the words before it mean. Of an assumption, a condition or a definition the explanation counts: `Suppose that $x$ is large, that
is, $x>5$.` assumes `$x>5$`. Of a statement both are claimed, where both are read. A restatement that says itself what it is (`Let …, that is, let …`,
`$A$ if $B$, that is, if $C$, then $D$`) stands for the whole sentence: so the grammar reads it (`Grammar.skipThatIs`). -/

/-- `, that is,` in its other spellings: `$A$, i.e. $B$`, `$A$ (i.e., $B$)`, `$A$; that is, $B$`, `$A$, that is $B$`. -/
def thatIsStep (is : Items) : Step := (do
  let ie : List Codes := [w!"i", [46], w!"e", [46]]
  let opens : List Codes := [w!"if", w!"iff", w!"whenever", w!"when", w!"for", w!"there", w!"let", w!"suppose", w!"assume", w!"such", w!"with"]
  let long (i : Nat) : Option Nat :=
    let r := is.drop i
    if i == 0 then none else if starts ie r then some 4 else
    if !starts ph!"that is" r then none else
    let before : Option Codes := (is[i - 1]?).map (·.key)
    let next : Bool := match is[i + 2]? with
      | some (.mt ts) => isStatement ts
      | some x => x.isIn opens
      | none => false
    let comma : Bool := (is[i + 2]?).any (·.key == [44])
    if (before == some [59] || before == some [40]) && (comma || next) || before == some [44] && next then some 2 else none
  let i ← (List.range is.length).find? fun i => (long i).isSome
  let a := is.take i
  let r := dropComma (is.drop (i + (← long i)))
  -- (what stands after the parenthesis goes on after a comma)
  let (a, r) := if !(a.getLast?).any (·.key == [40]) then (a, r) else match r.findIdx? (·.key == [41]) with
    | some k =>
      let more := r.drop (k + 1)
      (a.dropLast, r.take k ++ (if more.isEmpty || more.head?.any (·.isIn [[44], [59]]) then more else say (posOf more) ph!"," ++ more))
    | none => (a, r)
  let a := dropCommaEnd a
  if a.isEmpty || r.isEmpty then none
  some [a ++ say (posOf r) ph!", that is ," ++ r] : Option (List Items)).toList

/-- The words that make a sentence an assumption, `Suppose now that`, `We assume further that`, and what it assumes. -/
def assumptionLead (is : Items) : Option (Items × Items) := do
  let i ← (is.take 6).findIdx? (·.isIn [w!"suppose", w!"assume"])
  if (is.take i).any fun x => x.isM || x.isIn [w!"if", w!"when", w!"whenever", w!"since", w!"for", w!"because", w!"not"] then none
  let r := is.drop (i + 1)
  match (r.takeWhile fun x => !x.isM).findIdx? (·.key == w!"that") with
  | some j => if j ≤ 4 then some (is.take (i + j + 2), r.drop (j + 1)) else none
  | none => if r.head?.any (·.isM) then some (is.take (i + 1), r) else none

/-- `Then $A$.` of an assumption, `Suppose that $A$.` and `Let $x$ be a real number such that $A$.`, where `$A$` joins statements with `if and only if`, `implies`, `so`, `that is` or `since`: its words
can be grouped in as many ways as in a claim. None for other sentences. -/
def assumedStatement (toks : List PTok) : Option (List PTok) := do
  let body := sentenceBody toks
  let is := items body
  let b ← match assumptionLead is with
    | some (_, x) => some x
    | none => if !(is.take 4).any (·.isIn [w!"let"]) then none else (cut [ph!"such that"] is).map (·.2.2)
  let links : List (List Codes) := iffWords ++ [ph!"implies", ph!"imply", ph!"so", ph!"hence", ph!"thus", ph!"therefore", ph!"since", ph!"because", ph!"that is", ph!", with"]
  if !startsClause b || has [w!"where", w!"let", w!"suppose", w!"assume"] b || (cut links b).isNone then none
  some (flat (say (posOf b) ph!"then" ++ b) ++ toks.drop body.length)

/-- The words with which the condition of an object begins. -/
def suchWords : List (List Codes) := [ph!"such that", ph!"so that", ph!"with the property that", ph!"with", ph!"satisfying", ph!"for which"]

/-- Whether the words are one condition, so that their restatement restates all of them: one clause, where `and` joins letters only. -/
def oneCondition (x : Items) : Bool :=
  let joinsLetters (i : Nat) : Bool := match x[i - 1]?, x[i + 1]? with
    | some (.mt a), some (.mt b) => !isStatement a && !isStatement b
    | _, _ => false
  !x.isEmpty && (clausesOf x).length == 1 &&
  !has [[44], [59], w!"or", w!"if", w!"iff", w!"unless", w!"when", w!"whenever", w!"but", w!"then", w!"provided", w!"where"] x &&
  (List.range x.length).all fun i => !(x[i]?).any (·.key == w!"and") || joinsLetters i

/-- Whether a restatement is an assumption or an introduction itself, which stands for the whole sentence. -/
def ownForce (r : Items) : Bool := (assumptionLead r).isSome || starts ph!"let" r

/-- The condition at the end of `b`: the words before it, its first words, and what it says. None where another clause follows it (`$A$ if $B$, whereas
$C$`). -/
def conditionAtEnd (b : Items) : Option (Items × List Codes × Items) :=
  let closed (y : Items) : Bool := (cut [ph!";", ph!", but", ph!", while", ph!", whereas", ph!", so", ph!", hence", ph!", thus", ph!", therefore"] y).isSome ||
    (cut [ph!", and"] y).any fun x => startsClause x.2.2
  let plain (x : Items × List Codes × Items) : Bool := !(cut (iffWords ++ conditionWords) x.2.2).isSome && !closed x.2.2 && !endsEven x.1 &&
    !(x.1.getLast?).any (·.isIn [w!"only", w!"not", w!"exactly", w!"precisely", w!"and", w!"except", w!"or"])
  ((cutLast iffWords b).filter plain).orElse fun _ => (cutLast conditionWords b).filter plain

/-- What `, that is,` restates in a sentence, an assumption, a condition, or what a definition demands: the words before that part, the part (`old`), its
restatement (`new`), and the words after it. The restatement speaks of the whole part if it repeats the word before it (`if $A$ and $B$, that is, if $C$`). -/
structure Restated where
  before : Items
  old : Items
  new : Items
  rest : Items
  whole : Bool

/-- The part of a sentence that `, that is,` restates. -/
def restatedPart (definition : Bool) (is : Items) : Option Restated := do
  let (a, _, r) ← cut [ph!", that is ,"] is
  let p := posOf r
  if ownForce r then none
  match assumptionLead a with
  | some (lead, x) =>
    let (pre, x) := front 4 x
    some ⟨lead ++ pre, x, (after [ph!"that"] r).getD r, [], starts ph!"that" r⟩
  | none =>
  let atEnd : Option Restated := do
    let (pre, b) := front 4 a
    let (x, w, y) ← conditionAtEnd b
    match after (if iffWords.contains w then iffWords else conditionWords) r with
    -- (`$A$ if and only if $B$, that is, if and only if $C$`: two claims, `restatedStep`)
    | some r' => if has [w!"then"] r' || (iffWords.contains w && !definition) then none else some ⟨pre ++ x ++ say p w, y, r', [], true⟩
    | none => if definition then some ⟨pre ++ x ++ say p w, y, r, [], false⟩ else none
  match a with
  | .wd w t :: a' =>
    -- `If A, that is, [if] B, then C`
    if w == w!"if" && !has [w!"then"] a' && has [w!"then"] r then
      let r' := (after [ph!"if"] r).getD r
      let i ← r'.findIdx? (·.key == w!"then")
      some ⟨[.wd w t], a', dropCommaEnd (r'.take i), say p ph!", then" ++ r'.drop (i + 1), starts ph!"if" r⟩
    -- `Let NP with A, that is, [with] B`
    else if w == w!"let" then
      let (np, _, x) ← cutLast suchWords a
      some ⟨np ++ say p ph!"such that", x, (after suchWords r).getD r, [], (after suchWords r).isSome⟩
    -- `For every NP with A, that is, [with] B, C`; after `with A, B, and C, that is, D` only where `, we have` ends the list
    else if w == w!"for" then
      let inside (x r : Items) (rest : Items) : Option Restated := (cutLast suchWords x).map fun (np, _, x) =>
        ⟨np ++ say p ph!"such that", x, (after suchWords r).getD r, rest, (after suchWords r).isSome⟩
      let (pre, b) := front 1 is
      match (cut [ph!", that is ,"] pre).map fun x => (x.1, dropCommaEnd x.2.2) with
      | some (x, d :: r') => inside x (d :: r') (say p ph!"," ++ b)
      | _ =>
        if has [[44]] a' then atEnd else
        let i ← (List.range r.length).find? fun i => (r[i]?).any (·.key == [44]) && startsClause (r.drop (i + 1))
        inside a (r.take i) (r.drop i)
    else atEnd
  | _ => atEnd

/-- The letters that a quantifier phrase of `b` or `there is` binds, known or not: those of the first formula after its first word. In `its norm there is
$r$`, at the end, `there` is a place. -/
def quantified (b : Items) : List Codes := match b with
  | [] => []
  | i :: rest =>
    let place : Bool := i.key == w!"there" && match rest with
      | [v, .mt ts] => v.isIn [w!"is", w!"are"] && !isStatement ts && !isSignature ts
      | _ => false
    if i.isIn binderWords && !place then
      (match rest.find? (·.isM) with
        | some (.mt ts) => match introNames ts with | [] => (singles ts).getD [] | ns => ns
        | _ => []) ++ quantified rest
    else quantified rest

/-- The parts of a sentence in front of the words that join a further statement: `$A$` in `$A$, in particular $B$ if $C$`, `$A$ as well as $B$ if $C$`, `$A$ because $B$ for $n>3$`, and `$A$ if $C$` in
`$A$ if $C$, as well as $B$`. The condition at the end is one of the statement beside it, and `$A$` is claimed without it (`Compile.frontDoubt`). None with a comma in front of this condition, `$A$, so $B$,
if $C$`: it is one of both. None in front of `and`, `so` and a semicolon where no condition stands behind them: there the statements are compared one by one (`Flex.divided`). None inside a condition,
`If $B_1$, $B_2$, and $B_3$, then $A$`, `$A$ if $B_1$, $B_2$, and $B_3$ for $n>3$`, or among what `imply` joins. The second value says whether the further statement names what `$A$` binds,
`there is an integer $k$ such that $k>n$, and such that $k>2$ if $n>1$`: then the sentence says of this `$k$` what `$A$` says, and more (`Compile.holdsMore`). In a list of conditions on it,
`such that $B_1$, $B_2$, and $B_3$ if $C$`, the part up to the first comma is the front, and so it is in a list of statements: `$A_1$` alone in `$A_1$ if and only if $C$, $A_2$ if $D$, and $B$`.
`known`: the letters in force. -/
def linkedFronts (known : List Codes) (ts : List PTok) : List (List PTok × Bool) :=
  let is := items (sentenceBody ts)
  let conditions : List Codes := [w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"assuming", w!"once", w!"for", w!"given", w!"long"]
  let links : List Codes := [w!"in", w!"as", w!"because", w!"since", w!"which", w!"and", w!"but", w!"while", w!"whereas", w!"so", w!"hence", w!"thus", w!"therefore", w!"consequently", w!"whence",
    w!"that", w!"i", w!"or", w!"equivalently", w!"namely", w!"meaning", w!"moreover", w!"furthermore", w!"conversely", w!"where"]
  let key (k : Nat) (ws : List Codes) : Bool := (is[k]?).any (·.isIn ws)
  -- (the words of a condition in front of its statement: from `opening`, at the beginning or behind a comma or a joining word, up to `then` or `we have`)
  let reasons : List Codes := [w!"since", w!"as", w!"because", w!"while", w!"although", w!"under", w!"with"]
  let opening (k : Nat) : Bool := key k (conditions ++ reasons) && (k == 0 || key (k - 1) ([44] :: [59] :: w!"that" :: w!"then" :: w!"also" :: w!"now" :: w!"particular" :: w!"fact" :: links))
  let closing (k : Nat) : Bool := key k [w!"then"] || (key k [w!"we"] && key (k + 1) [w!"have"])
  -- (`there is $k$ with $B_1$, $B_2$, and $B_3$`: what is said of an object, and no condition)
  let ofObject (c : Nat) : Bool := key c [w!"with"] && has [w!"there", w!"some"] (is.take c) &&
    !has [w!"every", w!"all", w!"each", w!"any", w!"for", w!"no"] ((is.take c).reverse.takeWhile fun x => !x.isIn [w!"there", w!"some"])
  let inCondition (i : Nat) : Bool :=
    let open' (c : Nat) : Bool := !(List.range i).any fun k => k > c && closing k
    ((List.range i).any fun c => opening c && open' c) && ((List.range is.length).find? fun k => k > i && (closing k || opening k)).any closing ||
    -- (the `and` of a list)
    (key (i + 1) [w!"and", w!"or"] && ((List.range i).reverse.find? fun c => key c (conditions ++ reasons) && !ofObject c).any fun c => open' c && (List.range i).any fun k => k > c && key k [[44]] &&
      !key (k + 1) (links ++ conditions ++ reasons ++ [w!"where", w!"we", w!"then", w!"by"]) && !(List.range i).any fun n => n > k && key n [w!"and", w!"or"])
  let fronts := (List.range is.length).filterMap fun i => do
    let r := is.drop i
    let mark ← r.head?
    let r ← if mark.key == [44] then (if (r[1]?).any (·.isIn links) && !starts [[44], w!"or"] r || starts [[44], w!"or", w!"equivalently"] r then some (r.drop 1) else none) else
      if mark.key == [59] then some (r.drop 1) else after [ph!"because", ph!"since", ph!"as well as", ph!"and such that", ph!"and also such that"] r
    if i == 0 || (is[i - 1]?).any (·.isIn [[44], [59]]) || inCondition i || starts ph!"and that" r then none
    -- (`$f$ is continuous as well as bounded if $C$`: no further statement)
    let said := r.takeWhile fun x => !x.isIn conditions
    -- (`$x>0$, $y>0$, and $z>0$ imply $x+y+z>0$`)
    if has [w!"imply"] said && !has [w!"and"] ((said.drop 1).takeWhile (!·.isIn [w!"imply"])) then none
    let divided : Bool := mark.isIn [[59], w!"and"] || (r.head?).any (·.isIn [w!"and", w!"but", w!"while", w!"whereas", w!"so", w!"hence", w!"thus", w!"therefore"])
    if (divided && said.length == r.length) || !(List.range (min 7 said.length)).any (fun k => (said.take k).all (!·.isM) && startsClause (said.drop k)) then none
    -- (`, if $C$`, `, where $x>1$`, `, as long as $C$`)
    let behindComma : Bool := (List.range r.length).any fun k => (r[k]?).any (·.key == [44]) &&
      ((r[k + 1]?).any (·.isIn (w!"where" :: conditions)) || starts ph!"as long as" (r.drop (k + 1)) || starts ph!"so long as" (r.drop (k + 1)))
    let a := is.take i
    let named : Bool := (boundIn known a ++ quantified a).any (lettersIn r).contains
    -- (`there is $t$ with $f(t)=0$ if $x\ne0$, where $t>x$`. Else a where-clause introduces a letter of its own, or it is about one of a range: `there is $y$ with $y\ge x$ for all real numbers $x$,
    -- where $x$ is negative`)
    let objects : List Codes := (List.range a.length).flatMap fun k => if (a[k]?).any (·.isIn [w!"there", w!"some"]) then
      (match (a.drop (k + 1)).find? (·.isM) with | some (.mt ts) => (match introNames ts with | [] => (singles ts).getD [] | ns => ns) | _ => []) else []
    if behindComma || ((r.head?).any (·.key == w!"where") && !((lettersIn r).any (fun v => objects.contains v && !known.contains v) && has conditions a)) then none
    -- (`there is no $k$ such that $B_1$, and such that $B_2$`: nothing is claimed of `$B_1$` alone. With a condition on the letters in force at the end, `if $n>1$`, the sentence is refused)
    let counted : Bool := (List.range a.length).any fun k => (a[k]?).any (·.isIn [w!"no", w!"most", w!"least", w!"many", w!"few", w!"exactly", w!"precisely", w!"unique"]) &&
      !(a[k + 1]?).any (·.isIn conditions)
    let ending := r.drop said.length
    let ranged : Bool := (ending.head?).any (·.key == w!"for") && (ending[1]?).any (·.isIn [w!"all", w!"every", w!"each", w!"any"])
    if named && counted && (ending.isEmpty || ranged || (lettersIn ending).any fun v => !known.contains v && !(lettersIn a).contains v) then none
    -- (`$K_F=1$, and $\lVert F\rVert=1$ for $F(x)=2x-1$`: what `F` is holds for the whole)
    let defined : Bool := match ending with
      | w :: .mt ts :: _ => w.key == w!"for" && (splitTop (· == .msym 61) (bodyOf ts)).any fun (l, _, _) => match lettersIn [fm 0 l] with
        | f :: xs => (lettersIn a).contains f && !xs.isEmpty && !xs.any known.contains
        | [] => false
      | _ => false
    if defined then none
    some (a, named)
  let cuts := fronts.flatMap fun (a, named) =>
    let states (x : Items) : Bool := (List.range (min 7 x.length)).any fun k => (x.take k).all (!·.isM) && startsClause (x.drop k)
    -- (the first comma of a list, `such that $B_1$, $B_2$`, `$A_1$ if $C$, $A_2$ if $D$`; not the one behind a condition in front)
    let first := if opening 0 && !(List.range a.length).any closing then none else
      (List.range a.length).find? fun k => (a[k]?).any (·.key == [44]) && !(a[k + 1]?).any (·.isIn (links ++ conditions ++ reasons ++ [w!"then", w!"we"])) && states (a.take k)
    let a := match first with | some k => a.take k | none => a
    if has [w!"either"] a || (first.any fun k => has [w!"or"] (is.drop k |>.takeWhile fun x => !x.isIn [w!"and"])) then [] else
    [(flat a ++ [⟨.punct 46, posOf (is.drop a.length), false⟩], named)]
  cuts.foldl (fun acc x => if acc.any (·.1.length == x.1.length) then acc else acc ++ [x]) []

/-- Whether the restatement speaks of an object that only the words before it introduce. -/
def Restated.speaksOfOld (avoid : List Codes) (p : Restated) : Bool :=
  let known := avoid ++ lettersIn p.before
  let bound := (boundIn known p.old ++ quantified p.old).filter fun l => !(boundIn known p.new ++ quantified p.new).contains l
  (lettersIn p.new).any bound.contains

/-- Whether a range behind the statement that is restated is one of the restatement too: `$x^2>1$ for $x>1$, that is, $x^3>1$`. -/
def Restated.underRange (p : Restated) : Bool := match cutLast [ph!"for"] p.old with
  | some (_, _, q) => !has [w!"for"] p.new && (lettersIn q).any (lettersIn p.new).contains
  | none => false

/-- Words of a condition made of statements that need not all hold. -/
def alternativeWords : List Codes := [w!"or", w!"if", w!"iff", w!"unless", w!"when", w!"whenever", w!"provided"]

/-- Whether the restatement of `$A$ implies $B$`, `$x>1$ implies $x^3>1$, that is, $x^3-1>0$`, can be one of `$B$` alone: it names every letter of `$B$`. (`$f(x)=f(y)$ implies $x=y$, that is, $f$ is
injective` says the whole again.) -/
def Restated.ofLast (p : Restated) : Bool := !p.whole && !has (w!"implies" :: alternativeWords) p.new && match cutLast [ph!"implies", ph!"imply", ph!"yields", ph!"gives", ph!"forces"] p.old with
  | some (a, _, b) => startsClause a && startsClause b && !(lettersIn b).isEmpty && (lettersIn b).all (lettersIn p.new).contains
  | none => false

/-- What the part says to introduce letters that nothing has introduced, and what therefore stays beside its restatement: all of it where a noun says what they
are (`$a$ and $b$ are coprime integers`, `$p$ is an odd prime`; not `$x$ is a small number`), or a word about integers says so of a letter that is none by its
name (`$p$ is prime`), and of `$x>0$ is small` and `$a,b\in\mathbb{Z}$ are coprime` the formulas. A letter that the part binds itself, in a range or with
`some`, is no new letter (`$f(x)\ge0$ for all $x$`). -/
def Restated.introduces (avoid : List Codes) (p : Restated) : Option Items :=
  let known := avoid ++ lettersIn p.before
  let own := boundIn known p.old ++ quantified p.old ++ (match cutLast [ph!"for"] p.old with | some (_, _, q) => lettersIn q | none => [])
  let subject := (p.old.takeWhile fun i => i.isM || i.isIn [[44], w!"and", w!"both"])
  if !(lettersIn subject).any (fun l => !known.contains l && !own.contains l) then none else
  let formulas := subject.filterMap fun i => match i with | .mt ts => some ts | _ => none
  match p.old.drop subject.length with
  | [] => if formulas.any fun ts => isSignature ts || (splitTop isRelTok (bodyOf ts)).any fun x => [w!"in", w!"subseteq", w!"subset", w!"subsetneq"].any (x.2.1.tok == .cmd ·) then
      some p.old else none
  | v :: np =>
    -- (`$a>0$ and $f(x)\ge a$ for all $x$`: the range stays with it)
    if v.isIn [w!"for"] then some p.old else
    let ws := np.takeWhile fun i => match i with | .wd w _ => !goesOn.contains w || [w!"a", w!"an"].contains w | .ot t => t.tok == .punct 45 | _ => false
    let last : Codes := ((ws.getLast?).map (·.key)).getD []
    let noun : Bool := (v.isIn [w!"is"] && np.head?.any (·.isIn [w!"a", w!"an"])) || (v.isIn [w!"are"] && (Grammar.DefForm.singular last).isSome)
    let number : Bool := [w!"number", w!"numbers", w!"real", w!"reals"].contains last && !has [w!"rational", w!"irrational", w!"prime", w!"natural", w!"complex", w!"whole",
      w!"even", w!"odd", w!"composite", w!"algebraic", w!"transcendental", w!"cardinal", w!"ordinal"] ws
    -- (`$a$ and $b$ are coprime, that is, $\gcd(a,b)=1$`: the formula says that they are integers)
    let byDivisor : Bool := p.new.any fun i => match i with | .mt ts => ts.any (·.tok == .cmd w!"gcd") | _ => false
    let ofIntegers : Bool := !byDivisor && v.isIn [w!"is", w!"are"] && (np.dropWhile (·.isIn [w!"both", w!"all"])).head?.any (·.isIn [w!"prime", w!"composite", w!"coprime", w!"odd", w!"even"]) &&
      (lettersIn subject).any fun l => !known.contains l && !Math.isIndexLetter l && !Flex.functionLetter l
    if (noun && !number) || ofIntegers then some p.old
    else if formulas.any fun ts => isStatement ts || isSignature ts then some subject else none

/-- The sentence with the restatement in the place of what it restates (`restatedPart`): of one condition, or of `$A$ or $B$` where it restates the
whole. Not where the restatement speaks of an object that only the words before it introduce, or where these say of a new letter what it is. -/
def replaced (definition : Bool) (avoid : List Codes) (is : Items) : Option Items := do
  let p ← restatedPart definition is
  if p.ofLast || !(oneCondition p.old || (p.whole && has alternativeWords p.old)) || p.new.isEmpty || p.speaksOfOld avoid || p.underRange || (p.introduces avoid).isSome then none
  else some (p.before ++ p.new ++ p.rest)

/-- After several conditions, `that is` may restate all of them or the last one alone. In both cases the conditions and the restatement hold together:
`Suppose that $A$ and $B$, that is, $C$` assumes the three. Not beside `or` or `if`, which leave no such reading. So does one condition that says what its
letters are (`Restated.introduces`). -/
def besideOld (definition : Bool) (avoid : List Codes) (is : Items) : Option (List Items) := do
  let p ← restatedPart definition is
  let ofLast := p.ofLast
  let kept := p.introduces avoid
  let p := match kept with | some old => { p with old } | none => p
  let others : List Codes := alternativeWords ++ [w!"but", w!"then", w!"where", [59]]
  if ofLast || (oneCondition p.old && kept.isNone) || has others p.old || p.new.isEmpty || p.speaksOfOld avoid then none else
  let at' := posOf p.new
  let list : Bool := has [[44]] p.old
  if definition then some [p.before ++ p.old ++ say at' ph!", and" ++ p.new]
  else if has [w!"suppose", w!"assume", w!"let"] (p.before.take 6) then some [p.before ++ p.old, say at' ph!"suppose further that" ++ p.new]
  -- (`$A$ if $B$, $C$, and $D$, that is, if $E$`: a further `, and` would begin a statement)
  else if has ([44] :: others) p.new || (list && p.rest.isEmpty) then none
  -- (after a list with commas, one more item)
  else some [p.before ++ p.old ++ say at' (if list then ph!", and" else ph!"and") ++ p.new ++ p.rest]

/-- The sentence `toks` as it is read: with `, that is,` for `i.e.`, and with a restatement of an assumption, a condition or a definition in its place; a
definition with several conditions demands them and the restatement. -/
def restatement (defining : Bool) (avoid : List Codes) (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  if !has [w!"is", w!"e"] is then toks else
  let spelled := match thatIsStep is with | [[s]] => some s | _ => none
  let is := spelled.getD is
  let definition := defining || has [w!"called", w!"call", w!"say", w!"said"] is
  let one : Option Items := (replaced definition avoid is).orElse fun _ => match besideOld definition avoid is with | some [s] => some s | _ => none
  match one, spelled with
  | some s, _ => flat s ++ toks.drop body.length
  | none, some s => flat s ++ toks.drop body.length
  | none, none => toks

/-- A quantified subject and what is said of it, `every element $x$ of $A$` and `is large`. Only where the subject names its letter. -/
def quantifiedSubject (b : Items) : Option (Items × Items) := do
  if !b.head?.any (·.isIn [w!"every", w!"each", w!"all", w!"any"]) then none
  let j ← b.findIdx? (·.isM)
  let v ← (b.drop j).findIdx? (·.isIn verbWords)
  if has [w!"that", w!"which", w!"such", w!"whose", [44]] (b.take (j + v)) then none else some (b.take (j + v), b.drop (j + v))

/-! ### What stands behind two joined statements

`$A$ is equivalent to $B$, which is equivalent to $C$` is a chain like `$A\iff B\iff C$`: every two neighbours are equivalent. `$A$ implies $B$, which is
equivalent to $C$` states that `$B$` and `$C$` are equivalent. Of the other explanations behind two joined statements (`$A$ implies $B$, that is, $C$`,
`$A$ if and only if $B$, which means that $C$`), nothing says whether they speak of the last statement or of all that stands before them. -/

/-- `or equivalently`, between two statements that say the same. -/
def equivalentLinks : List (List Codes) := [ph!", or equivalently ,", ph!", or , equivalently ,", ph!", or equivalently", ph!"or , equivalently ,",
  ph!"or equivalently ,", ph!"or equivalently", ph!", equivalently ,", ph!"; equivalently ,", ph!", equivalently"]

/-- What an explanation says of the statement before it: another one that says the same (`inserted`: with `or equivalently`), the same statement again,
or a consequence. -/
inductive Explains where
  | same (inserted : Bool)
  | again
  | drawn

/-- An explanation of the statement before it, `, which is equivalent to $C$`, `, that is, $C$`, `, which means that $C$`, and what it says. -/
def explanation (x : Items) : Option (Explains × Items) :=
  let nouns (r : Items) : Items := (after (statementNouns ++ [ph!"saying that", ph!"the fact that"]) r).getD r
  let behind (v : List Codes) (y : Items) : Option (Explains × Items) := (afterWords v y).bind fun r => if r.any (·.isM) then some (.same false, nouns r) else none
  (after equivalentLinks x).map (fun r => (Explains.same true, nouns r)) <|>
  (after [ph!", that is ,"] x).map (fun r => (Explains.again, r)) <|>
  (after [ph!", which", ph!", and this", ph!"and this", ph!"; this", ph!", and the latter", ph!"and the latter", ph!", the latter"] x).bind (fun y =>
    let y := (after insideAdverbs y).getD y
    behind ph!"is equivalent to" y <|> behind ph!"are equivalent to" y <|>
      (impliesWords.findSome? fun v => afterVerb [v] y).map (fun r => (Explains.drawn, r))) <|>
  (after [ph!","] x).bind fun y => ([w!"implying", w!"showing", w!"proving", w!"giving", w!"yielding", w!"establishing", w!"meaning"].findSome? fun v =>
    afterVerb [v] y).map (fun r => (Explains.drawn, r))

/-- The signs `\iff` and `\implies`, in every spelling: whether the sign is one of equivalence. -/
def linkSign (t : Tok) : Option Bool :=
  if [w!"iff", w!"Leftrightarrow", w!"Longleftrightarrow"].any (t == .cmd ·) then some true
  else if [w!"implies", w!"Rightarrow", w!"Longrightarrow", w!"impliedby", w!"Leftarrow", w!"Longleftarrow"].any (t == .cmd ·) then some false
  else none

/-- Two joined statements: the first, the second, whether they are equivalent, and whether the words are those of the standard form. -/
structure Joined where
  first : Items
  last : Items
  same : Bool
  standard : Bool

/-- `$A$ if and only if $B$`, `$A$ is equivalent to $B$`, `$A$ implies $B$`, `$A\iff B$`, at the last of the links. -/
def lastJoined (b : Items) : Option Joined :=
  let nouns (r : Items) : Items := (after statementNouns r).getD r
  let states (x : Items) : Bool := match nouns x with
    | [.mt ts] => isStatement ts
    | x => x.length > 1 && startsClause x && x.any (·.isIn verbWords)
  match cutLast (iffWords ++ [ph!"is equivalent to", ph!"implies that", ph!"implies"]) b with
  | some (x, w, y) =>
    let x := dropCommaEnd x
    if iffWords.contains w then some ⟨x, nouns y, true, true⟩
    else if !states x then none
    else some ⟨nouns x, nouns y, w == ph!"is equivalent to", w != ph!"is equivalent to"⟩
  | none => match b.getLast? with
    | some (.mt ts) =>
      let ts := bodyOf ts
      let sign (i : Nat) : Option Bool := ((ts[i]?).bind fun t => linkSign t.tok).bind fun e =>
        if (splitTop (fun t => (linkSign t).isSome) ((ts.drop i))).any (fun x => x.1.isEmpty) && (splitTop (fun t => (linkSign t).isSome) (ts.take (i + 1))).isSome then some e else none
      ((List.range ts.length).reverse.find? fun i => (sign i).isSome).bind fun i => (sign i).map fun e =>
        ⟨b.dropLast ++ [fm (posOf b) (ts.take i)], [fm (posOf b) (ts.drop (i + 1))], e, true⟩
    | _ => none

/-- Whether a condition in words stands at a statement: `$A$ if $B$`, `$A$ whenever $B$`, `$A$ only if $B$`, `$A$ unless $B$`. -/
def hasCondition (b : Items) : Bool :=
  let words := conditionWords ++ [ph!"unless", ph!"only if"]
  match cut iffWords b with
  | some (x, _, y) => (cut words x).isSome || (cut words y).isSome
  | none => (cut words b).isSome

def unclearExplained : Codes :=
  w!"the words after two connected statements ($A$ if and only if $B$, $A$ implies $B$, $A$ if $B$) that say one of them again or say more (`which is equivalent to`, `that is`, `which means that`) may refer to the last one or to all that stands before them: write a sentence of its own that names what it refers to ($B$ if and only if $C$)"

def unclearThatIs : Codes :=
  w!"`that is` after a condition may restate the condition or the whole statement: repeat the word of the condition ($A$ if $B$, that is, if $C$), or give the restatement a sentence of its own ($A$ if $B$. That is, if $B$, then $C$)"

def unclearInserted : Codes :=
  w!"`or equivalently` stands inside a statement here, and the words do not say where that statement goes on: write two sentences ($A$ if and only if $C$. Moreover, $A$ if and only if $B$)"

/-- Whether words without a formula behind `suppose` deny what is claimed: `the contrary`, `otherwise`, `not`, `the claim is false`, `this is not the case`. -/
def denied (r : Items) : Bool :=
  let r := r.filter fun i => !i.isIn [w!"that", w!"now", [44]]
  let nouns : List Codes := [w!"claim", w!"statement", w!"assertion", w!"conclusion", w!"theorem", w!"lemma", w!"proposition", w!"corollary", w!"result", w!"this", w!"it"]
  !r.any (·.isM) && ((after [ph!"the contrary", ph!"to the contrary", ph!"the opposite", ph!"the negation", ph!"otherwise", ph!"not"] r).isSome ||
    (has nouns (r.take 3) && has [w!"false", w!"wrong", w!"untrue", w!"incorrect", w!"fails", w!"fail", w!"not"] r))

/-- Whether the words in front of a restatement choose a case, or say what the text does with one: `We first consider the easy case, that is, $x\le1$.`, `We exclude the
trivial case, that is, $x\le1$.`, `The second case is similar, that is, $x>1$.` They state nothing, and no more does the restatement. -/
def choosesCase (a : Items) : Bool :=
  let ws := a.filter fun i => !i.isIn [w!"first", w!"now", w!"next", w!"then", w!"finally", w!"also", w!"again", w!"only", w!"here", w!"may", w!"can", w!"will", w!"shall", [44]]
  let ws := (after [ph!"we", ph!"one", ph!"i", ph!"let us", ph!"it remains to", ph!"we have to"] ws).getD ws
  ws.head?.any (·.isIn [w!"consider", w!"treat", w!"discuss", w!"study", w!"examine", w!"turn", w!"restrict", w!"exclude", w!"omit", w!"skip", w!"ignore", w!"disregard",
      w!"take", w!"choose", w!"pick", w!"fix", w!"start", w!"begin", w!"continue", w!"proceed", w!"deal", w!"handle", w!"pass", w!"focus", w!"concentrate", w!"distinguish"]) ||
    ((ws.takeWhile fun i => !i.isM && !i.isIn verbWords).getLast?).any (·.isIn [w!"case", w!"cases"])

/-- The sentence with the restatement in the place of what it restates, or a restated statement as two claims. Not where the restatement speaks of an object
that only the words before it introduce. -/
def restatedStep (c : Ctx) (is : Items) : Step :=
  let definition := c.defining || has [w!"called", w!"call", w!"say", w!"said"] is
  if (restatedPart definition is).isSome then (((replaced definition c.avoid is).map ([·])).orElse fun _ => besideOld definition c.avoid is).toList else (do
    let (a, _, r) ← cut [ph!", that is ,"] is
    let p := posOf r
    -- (`Since $0<1$, we have $n^2$ is even; moreover, $n$ is nice, that is, …`: the sentence ends at the semicolon first)
    if has [[59]] a then none
    -- (`It suffices to show that $x>2$, that is, $x-2>0$.` claims neither of the two)
    if Grammar.withholdsRestated (a.filterMap fun i => match i with | .wd w _ => some (Grammar.lower w) | i => if i.key == [44] then some [44] else none) then none
    -- (not inside the phrase in front)
    if has ph!"is" (front 4 is).1 && (cut [ph!", that is ,"] (front 4 is).1).isSome then none
    if ownForce r || definition || !(c.inResult || c.inProof) then none
    -- (`Assume the contrary, that is, $x>1$.`, `Suppose the claim is false, that is, $x>1$.`: what is assumed, and no claim)
    if let some i := (a.take 6).findIdx? (·.isIn [w!"suppose", w!"assume"]) then
      if !(a.take i).any fun x => x.isM || x.isIn [w!"if", w!"when", w!"whenever", w!"since", w!"because", w!"not"] then
        let against := c.inProof && (denied (a.drop (i + 1)) || has [w!"contradiction"] (a.take i))
        return [[(if against then say p ph!"suppose , for contradiction , that" else a.take (i + 1) ++ say p ph!"that") ++ r]]
    -- (`either $a<b$, that is, $b-a>0$, or $a\ge b$`: both statements belong to this case. Words without a reading are left out, as elsewhere)
    if let some i := (List.range a.length).reverse.find? fun i => (a[i]?).any (·.isIn [w!"either"]) then
      -- (`which carries no mass either`: nothing follows it)
      if !has [w!"or"] (a.drop i) && (a[i + 1]?).isSome && !(a[i + 1]?).any (·.isIn [w!"case", w!"cases", w!"way", w!"of", w!"one", w!"side"]) then
        let r : Items := match (r.zipIdx.filter fun (x : Item × Nat) => x.1.isIn [w!"or"]) with
          | [(o, k)] => dropCommaEnd (r.take k) ++ say (posOf (o :: r.drop k)) ph!"," ++ r.drop k
          | _ => r
        return if has [w!"or"] r then [[a ++ say p ph!", which means that" ++ r], [a.take (i + 1) ++ r]] else []
    if choosesCase a && !has [w!"or"] r then none
    if starts ph!"let" a then
      -- `Let $n$ be an even integer, that is, B`: the phrase introduces the object, and stays. `Let $f\\colon A\\to B$ be tame, that is, B`: words after `be`
      -- without a noun only say what the restatement explains
      let assumed := say p ph!"suppose further that" ++ r
      return ← if (cut suchWords a).isSome then none else some ([a, assumed] :: match a with
        | l :: .mt x :: .wd b _ :: ws => if b == w!"be" && !(introNames x).isEmpty && !has [w!"a", w!"an", w!"the", w!"and"] ws then [[[l, .mt x], assumed]] else []
        | _ => [])
    let (pre, b) := front 4 a
    let known := c.avoid ++ lettersIn pre
    -- (`For fixed $u<1$, the function is small, that is, for every $u\in A$, we have $B$`: the restatement introduces the letter itself, and has nothing of the
    -- range in front)
    let again : Bool :=
      let ranged := pre.flatMap fun i => match i with | .mt ts => introNames ts | _ => []
      !ranged.isEmpty && ranged.all (quantified (front 4 r).1).contains
    let ahead := if again then [] else pre
    match conditionAtEnd b with
    | some (x, w, _) =>
      if !iffWords.contains w then none else
      let r' ← after iffWords r
      some [[pre ++ b, pre ++ x ++ say p w ++ r'], [pre ++ x ++ say p w ++ r']]
    | none =>
    if has [w!"if", w!"iff", w!"unless"] b then none
    -- (`$f(2)=4$, so $f$ is tame, that is, $f(3)=9$`, `$f(2)=4$ and $f$ is tame, that is, $f(3)=9$`: what stands before the last clause is a claim of its
    -- own, and no part of what the restatement says again)
    let claims (x : Items) : Bool := x.any fun i => match i with
      | .mt ts => isStatement ts && !r.any fun j => match j with | .mt us => us.map (·.tok) == ts.map (·.tok) | _ => false
      | _ => false
    -- (or in words, `$n^2$ is even, and $n$ is nice, that is, $n^2+n$ is even`)
    let said (x : Items) : Bool := claims x || !x.any fun i => match i with | .mt ts => isStatement ts | _ => false
    if (cutClause b).any fun x => said x.1 then none
    -- (`It follows that $n^2$ is even, and $n$ is nice, that is, …`, `Since $0<1$, we have …`)
    let (words, stated) := frontAndStatement b
    if !words.isEmpty then
      if let some (x, _, y) := cutLast [ph!"and", ph!"but", ph!"while", ph!"whereas"] stated then
        if startsClause x && startsClause y && !oneSubject [] x y && said x then return [[pre ++ words ++ x, pre ++ y ++ say p ph!", that is ," ++ r]]
    if let some (x, _, y) := cutLast [ph!"and", ph!"but", ph!"while", ph!"whereas"] b then
      if startsClause x && startsClause y && !oneSubject [] x y && said x then return [[pre ++ x, pre ++ y ++ say p ph!", that is ," ++ r]]
      -- (`$n$ is odd and nice, that is, $n^2+n$ is even`: that `n` is odd is claimed too, where it is read)
      let word (i : Item) : Bool := match i with | .wd w _ => !([w!"a", w!"an", w!"the", w!"not"].contains w || verbWords.contains w) | _ => false
      let adjective (z : Items) : Bool := match (after [ph!"not"] z).getD z with | [i] => word i | _ => false
      let whole : Option (Items × Items) := (List.range x.length).findSome? fun k => match (x[k]? : Option Item) with
        | some v => if k > 0 && v.isIn [w!"is", w!"are"] && adjective (x.drop (k + 1)) then some (x.take (k + 1), x.drop (k + 1)) else none
        | none => none
      if let some (subject, _) := whole then
        if adjective y then return [[a, ahead ++ r], [pre ++ x, ahead ++ r], [pre ++ subject ++ y, ahead ++ r], [ahead ++ r]]
    -- (`$x$ is large for $x>1$, that is, $B$`)
    if let some (x, w, [.mt ts]) := cutLast [ph!"for"] b then
      if isStatement ts && (letters ts).any (lettersIn r).contains then
        return if has [w!"for"] r then [[pre ++ r]] else [[pre ++ x ++ say p w ++ [.mt ts], pre ++ r ++ say p w ++ [.mt ts]], [pre ++ r ++ say p w ++ [.mt ts]]]
    match after [ph!"there is", ph!"there are", ph!"there exists", ph!"there exist"] b with
    | some nr =>
      let own := quantified b
      if !(lettersIn r).any own.contains then some [[a, pre ++ r], [pre ++ r]] else
      let r' := (after suchWords r).getD r
      -- (`There is exactly one real number $x$ with $x^3=8$, that is, $x=2$.`: the restatement is no further condition on the objects that are counted)
      let counted : Bool := has [w!"no", w!"exactly", w!"precisely", w!"most", w!"unique", w!"finitely", w!"only", w!"just", w!"fewer"] (nr.takeWhile (!·.isM))
      if counted || (quantified r').any own.contains then none
      let such := say p ph!"such that" ++ r'
      match cut suchWords nr with
      | some (np, _, y) =>
        if has [w!"or"] y || has [w!"or"] r' then none
        some [[a ++ say p ph!"and" ++ r'], [pre ++ b.take (b.length - nr.length) ++ np ++ such]]
      -- (`there is an element $x$ of $A$ that is large, that is, B`)
      | none => match cut [ph!"that is", ph!"which is", ph!"that has", ph!"which has"] nr with
        | some (np, _, _) => some [[a ++ such], [pre ++ b.take (b.length - nr.length) ++ np ++ such]]
        | none => some [[a ++ such]]
    | none =>
      match binderAtEnd b with
      | some (x, q) =>
        if (lettersIn r).any (quantified q).contains then some [[pre ++ q ++ x, pre ++ q ++ r], [pre ++ q ++ r]] else some [[a, pre ++ r], [pre ++ r]]
      | none =>
        let bound := (boundIn known b ++ quantified b).filter fun l => !(quantified r).contains l
        if !(lettersIn r).any bound.contains then some [[a, ahead ++ r], [ahead ++ r]] else
        -- (`every element $x$ of $A$ is large, that is, B`)
        let (np, _) ← quantifiedSubject b
        let every := pre ++ say p ph!"for" ++ np ++ say p ph!", we have" ++ r
        some [[a, every], [every]] : Option Step).getD []

/-- The restatement alone, `The operator $T$ is self-adjoint, and its norm is $r$, that is, $B$`, as the last resort: the clauses in front of the last one are words without a statement in a
formula, and nothing reads them. The restatement is claimed, and the check lists the words in front of it, as behind a single clause (`restatedStep`). -/
def restatedAlone (c : Ctx) (is : Items) : Step :=
  let definition := c.defining || has [w!"called", w!"call", w!"say", w!"said"] is
  if definition || !(c.inResult || c.inProof) || (restatedPart definition is).isSome then [] else (do
    let (a, _, r) ← cut [ph!", that is ,"] is
    if ownForce r || choosesCase a || (conditionAtEnd a).isSome ||
      has [[59], w!"or", w!"either", w!"let", w!"suppose", w!"assume", w!"if", w!"iff", w!"unless", w!"when", w!"whenever", w!"provided"] a then none
    if Grammar.withholdsRestated (a.filterMap fun i => match i with | .wd w _ => some (Grammar.lower w) | i => if i.key == [44] then some [44] else none) then none
    let (pre, b) := front 4 a
    let (x, _, _) ← (cutClause b).orElse fun _ => cutLast [ph!"and", ph!"but", ph!"while", ph!"whereas"] b
    if x.any fun i => match i with | .mt ts => isStatement ts | _ => false then none
    -- (`its norm there is $r$`: `there` is a place)
    let b' := match b.reverse with
      | .mt ts :: v :: t :: before => if t.key == w!"there" && v.isIn [w!"is", w!"are"] && !isStatement ts && !isSignature ts then before.reverse else b
      | _ => b
    let bound := (boundIn (c.avoid ++ lettersIn pre) b' ++ quantified b').filter fun l => !(quantified r).contains l
    if (lettersIn r).any bound.contains then none
    let ranged := pre.flatMap fun i => match i with | .mt ts => introNames ts | _ => []
    some [[(if !ranged.isEmpty && ranged.all (quantified (front 4 r).1).contains then [] else pre) ++ r]] : Option Step).getD []

/-- The finding about a restatement after `$A$ or $B$`: it may restate both conditions or the last one alone, and no reading is right in both cases. -/
def unclearAlternatives (definition : Bool) (toks : List PTok) : Option Unclear := do
  let is := items (sentenceBody toks)
  let is := match thatIsStep is with | [[s]] => s | _ => is
  let p ← restatedPart definition is
  let sentence (s : Items) : List PTok := flat s ++ [period (posOf s)]
  if p.ofLast then some ⟨unclearExplained, [sentence p.old, sentence p.new]⟩ else
  if p.whole || oneCondition p.old || !has alternativeWords p.old then none else
    some ⟨w!"`that is` may restate all the conditions before it or the last one alone: repeat the word before them where it restates all (if $A$ or $B$, that is, if $C$), else put the restated condition first (if $B$, that is, $C$, or $A$)", [sentence (p.before ++ p.old ++ p.rest), sentence (p.before ++ p.new ++ p.rest)]⟩

/-- The sentences of a claim `$A$ or $B$, that is, $C$` that show what `C` says again: `$A$`, `$C$`, and `$C$ whenever $A$` in one of the wordings `follows`. `words`: those of the
restatement, `that is` or `which means that`. It `asks` whether `C` restates `$B$` alone, unless `C` speaks of the first part too (`$x$ is zero or $y$ is zero, that is, $xy=0$`). -/
structure RestatedChoice where
  words : Codes
  first : List PTok
  last : List PTok
  follows : List (List PTok)
  asks : Bool

/-- The finding about such a claim, `$x\ge0$ or $x$ is negative, that is, $x<0$`: the restatement may be one of all that stands before it or of the last part. -/
def restatedChoiceText (words : Codes) : Codes :=
  w!"`" ++ words ++ w!"` may restate all that stands before it or the last part alone: give the restatement a sentence of its own ($A$ or $B$. That is, $C$), or leave the words in front of it out ($A$ or $C$)"

/-- The parts of such a claim. -/
def restatedChoice (toks : List PTok) : Option RestatedChoice := do
  let is := items (sentenceBody toks)
  let is := match thatIsStep is with | [[s]] => s | _ => is
  let sentence (s : Items) : List PTok := flat s ++ [period (posOf s)]
  if has [w!"called", w!"call", w!"say", w!"said"] is || (restatedPart false is).isSome then none
  let (a, w, r) ← cut [ph!", that is ,", ph!", which means that", ph!", which means", ph!", meaning that", ph!", meaning"] is
  if ownForce r || has (w!"either" :: alternativeWords) r then none
  let (pre, b) := front 4 a
  -- (`For every real number $x$ we have $A$ or $B$`)
  let (pre, b) := match (if starts ph!"for" b then (List.range b.length).find? fun i => starts ph!"we have" (b.drop i) else none) with
    | some i => (pre ++ b.take (i + 2), b.drop (i + 2))
    | none => (pre, b)
  let b := (after [ph!"we have either", ph!"we have", ph!"either"] b).getD b
  if has (w!"either" :: alternativeWords.drop 1) b then none
  let (x, _, y) ← cutLast [ph!"or"] b
  if !verbAhead x || !startsClause y then none
  let ifFirst : List Items := if pre.any (·.isM) then [] else [say (posOf x) ph!"if" ++ x ++ say (posOf r) ph!", then" ++ r]
  some ⟨w!" ".intercalate (w.filter (· != [44])), sentence (pre ++ x), sentence (pre ++ r), ((pre ++ r ++ say (posOf r) ph!"whenever" ++ x) :: ifFirst).map sentence,
    !(lettersIn r).any fun l => (lettersIn x).contains l && !(lettersIn y).contains l⟩

/-- The finding about a restatement beside alternatives that a sentence claims: `$A$ or $B$, that is, $C$` claims `$C$` only where it restates both (where `restatedChoice` finds the
parts, `C` itself decides), and `$B$, that is, $C$, or $A$` claims neither `$B$` nor `$C$` where it restates `$B$` alone. (Of conditions see `unclearAlternatives`.) Predicates are one
statement, `$x$ is positive or zero, that is, $x\ge0$`. -/
def unclearRestatedOr (toks : List PTok) : Option Unclear := do
  let is := items (sentenceBody toks)
  if !has [w!"or"] is || has [w!"called", w!"call", w!"say", w!"said"] is then none
  let is := match thatIsStep is with | [[s]] => s | _ => is
  let (a, _, r) ← cut [ph!", that is ,", ph!"; that is ,"] is
  let (pre, b) := front 4 a
  if ownForce r || starts ph!"let" a || (assumptionLead a).isSome || (restatedPart false is).isSome || (conditionAtEnd b).isSome ||
    (cut equivalentLinks a).isSome then none
  let sentence (s : Items) : List PTok := flat s ++ [period (posOf s)]
  let last := ((b.reverse.findIdx? (·.key == w!"or")).map (b.length - 1 - ·)).getD 0
  if last > 0 && startsClause (dropCommaEnd (b.take last)) && startsClause (b.drop (last + 1)) then
    if (restatedChoice toks).isSome then none
    -- (`the minimizer is an upper extremizer $A$ or $B$ itself, that is, …`: two objects)
    if (match b.drop (last + 1) with | [.mt ts, i] => !isStatement ts && i.isIn [w!"itself", w!"themselves", w!"alone"] | _ => false) then none
    some ⟨w!"`that is` may restate all the statements before it or the last one alone: write the restatement in the place of what it restates ($A$ or $C$), or give it a sentence of its own ($A$ or $B$. That is, $C$.)",
      [sentence (pre ++ b), sentence (pre ++ r)]⟩
  else
    -- (`either $A$, that is, $B$, or $C$` says what belongs together)
    if has [w!"either"] b || r.head?.any (·.isIn [w!"for", w!"if", w!"either", w!"there", w!"whenever", w!"every", w!"each"]) then none
    let (c, _, x) ← cut [ph!", or"] r
    if !startsClause c || !startsClause x then none
    some ⟨w!"the words after `, or` may go on with the restatement behind `that is` or with the statement before it: write the restatement in the place of what it restates ($B$ or $C$), or give it a sentence of its own ($A$. That is, $B$ or $C$.)",
      [sentence (pre ++ b), sentence (pre ++ c), sentence (pre ++ x)]⟩

/-- The finding about a restatement after a condition (`$A$ if $B$, that is, $C$`), where it may restate the condition or the whole statement. -/
def unclearRestatement (definition : Bool) (toks : List PTok) : Option Unclear := do
  let is := items (sentenceBody toks)
  let is := match thatIsStep is with | [[s]] => s | _ => is
  let (a, _, r) ← cut [ph!", that is ,"] is
  let sentence (s : Items) : List PTok := flat s ++ [period (posOf s)]
  match restatedPart definition is with
  | some _ => none
  | none =>
    if ownForce r || definition || has [w!"if", w!"iff", w!"whenever", w!"when", w!"unless", w!"provided"] r then none
    let _ ← conditionAtEnd (front 4 a).2
    some ⟨unclearThatIs, [sentence a, sentence r]⟩

/-- The finding about a restatement behind words that choose a case (`choosesCase`): `We first consider the easy case, that is, $x\le1$.` -/
def unclearCase (toks : List PTok) : Option Unclear := do
  let is := items (sentenceBody toks)
  let is := match thatIsStep is with | [[s]] => s | _ => is
  let (a, _, r) ← cut [ph!", that is ,", ph!"; that is ,"] is
  if !choosesCase a || has [w!"or", w!"suppose", w!"assume"] r || has [w!"suppose", w!"assume"] (a.take 6) then none
  some ⟨w!"these words speak of a case, and they do not claim what stands behind `that is`: write the case as an assumption (Suppose first that $x\\le1$.)", [flat r ++ [period (posOf r)]]⟩

/-- `If A, B` where the front does not find the comma, and `Assuming that A, B`, `Whenever A, B`,
`Provided that A, B`: `If A, then B`. -/
def leadingCondition (is : Items) : Step :=
  match conditionWords.find? (starts · is) with
  | some p =>
    if p == ph!"if" then [] else
    let r := is.drop p.length
    let ends := (List.range r.length).filter fun i => (r[i]?).any (·.key == [44]) && startsClause (r.take i) &&
      startsClause ((after [ph!"then"] (r.drop (i + 1))).getD (r.drop (i + 1)))
    -- (`Whenever $x>0$, $y>0$, we have …`: the comma before the words)
    let words (i : Nat) : Bool := (r[i + 1]?).any (·.isIn [w!"we", w!"then", w!"there", w!"the", w!"it", w!"one"])
    match (match ends with | [i] => some i | _ => ends.find? words) with
    | some i =>
      let b := (after [ph!"then"] (r.drop (i + 1))).getD (r.drop (i + 1))
      [[say (posOf is) ph!"if" ++ r.take i ++ say (posOf is) ph!", then" ++ dropComma b]]
    | none => []
  | none => []

/-- The letter of the sequence that a formula names: `x` of `$(x_n)$`, `$(x_n)_{n\ge1}$` and `$\{x_n\}$`. Beside a number `x` it is named as `letters` names it, another letter
than `x` (`Marks.ownNames`). -/
def sequenceLetter (ts : List PTok) : Option Codes := match bodyOf ts with
  | o :: x :: s :: r =>
    let symKey (t : PTok) : Codes := match t.tok with
      | .cmd n => if n.take 2 == [64, 59] then n else Flex.symKey t
      | _ => Flex.symKey t
    if !(o.tok == .msym 40 || o.tok == .csym 123) || s.tok != .msym 95 || (symKey x).isEmpty then none else
    let close (t : PTok) : Bool := t.tok == .msym 41 || t.tok == .csym 125
    let range (r : List PTok) : Bool := r.isEmpty || r.head?.any (·.tok == .msym 95)
    match r with
    | i :: e :: r => if Math.isIndexLetter (symKey i) && close e && range r then some (symKey x)
        else match r with
          | b :: e' :: r => if i.tok == .lbrace && Math.isIndexLetter (symKey e) && b.tok == .rbrace && close e' && range r then some (symKey x) else none
          | _ => none
    | _ => none
  | _ => none

/-- Whether a formula is a condition of its own and introduces nothing (`Math.alsoMark`). -/
def isAlso (ts : List PTok) : Bool := (bodyOf ts).head?.any (·.tok == .cmd Math.alsoMark)

/-- The letters that a formula introduces: `$x$`, `$x,y$`, `$x>1$`, `$1\le k<n$`, `$x\in A$`, `$U\subseteq X$`, `$f,g\colon A\to B$`, `$(x_n)$`. -/
def introduces (c : Ctx) (ts : List PTok) : List Codes :=
  if isAlso ts then [] else
  if let some x := sequenceLetter ts then (if c.avoid.contains x then [] else [x]) else
  match mapName ts with
  | some f => (letters f).filter (!c.avoid.contains ·)
  | none =>
    if isSignature ts then ((introOf ts).map fun (ns, _, _) => ns.flatMap letters).getD [] |>.filter (!c.avoid.contains ·) else
    match (singles ts).orElse fun _ => listed ts with
    | some ls => if ls.all (!c.avoid.contains ·) then ls else []
    | none =>
      let rs := relsOf ts
      if !rs.isEmpty && rs.all isBound then new c ts
      else match splitTop isRelTok (bodyOf ts) with
        | some (l, r, _) =>
          if [w!"in", w!"subseteq", w!"subset", w!"subsetneq"].any (r.tok == .cmd ·) && rs.length == 1 then (letters l).filter (!c.avoid.contains ·) else []
        | none => []

/-- The letters that the binder of a noun phrase or of a formula binds anew: those of its first formula. -/
def newLetters (c : Ctx) (r : Items) : List Codes :=
  match r.filterMap fun x => match x with | .mt ts => some ts | _ => none with
  | ts :: _ => introduces c ts
  | [] => []

/-- Whether the parenthesis that is open at the depth `d` closes with the last of the tokens. -/
def closesAtEnd : Nat → List PTok → Bool
  | _, [] => false
  | d, t :: r =>
    if t.tok == .msym 40 then closesAtEnd (d + 1) r
    else if t.tok == .msym 41 then (if d ≤ 1 then r.isEmpty else closesAtEnd (d - 1) r)
    else closesAtEnd d r

/-- `c` of `c(x,y)`, a number named with the letters on which it depends: they are no letters that the phrase introduces. -/
def headName (ts : List PTok) : List PTok :=
  let name := ts.takeWhile (·.tok != .msym 40)
  if !(lettersIn [fm 0 name]).isEmpty && closesAtEnd 0 (ts.drop name.length) then name else ts

/-- The letters before the first relation sign of a formula that introduces objects: `n` of `n>2` and of `n<m`, `x` and `y` of `x,y\in A`, `i` of
`1\le i\le n`, `c` of `c(x,y)>0`. -/
def headLetters (ts : List PTok) : List Codes :=
  let ls := introduces { avoid := [] } ts
  if isSignature ts then ls else
  let rec first : Nat → List PTok → List Codes
    | f + 1, t :: ts =>
      let here := (lettersIn [fm 0 (headName ((t :: ts).takeWhile (!isRelTok ·.tok)))]).filter ls.contains
      if here.isEmpty then first f (((t :: ts).dropWhile (!isRelTok ·.tok)).drop 1) else here
    | _, _ => []
  first (ts.length + 1) (bodyOf ts)

/-- `$a_2<1$ whenever $a_1<2$` about a sequence `(a_n)`: `$a_2<1$ if $a_1<2$`, a condition on its terms. (Behind `whenever`, a formula may introduce its letters, `whenever $x>0$`.)
`isTerm`: the names of the terms in force. `defining`: `called tame if $a_2<1$ whenever $a_1<2$` is `called tame if $a_1<2$ implies $a_2<1$`; a second `if` is not read there. -/
def ifForTerms (isTerm : Codes → Bool) (defining : Bool) (toks : List PTok) : List PTok :=
  if !toks.any (fun t => !t.math && t.tok == .word w!"whenever") then toks else
  let states (ts : List PTok) : Bool := (namesOf ts).any fun n => n.2.length > 1 && isTerm (nameKey n)
  let ends : List Codes := [[59], w!"then", w!"we", w!"it", w!"if", w!"iff", w!"whenever", w!"when", w!"unless", w!"for", w!"so", w!"hence", w!"thus", w!"therefore"]
  -- (the condition: in front of its statement up to the comma, and behind it up to a comma with words, `whenever $n>5$, $n<9$ and $a_1<2$`)
  let rec cond (front : Bool) : Items → Items
    | [] => []
    | i :: r => if i.isIn ends || (i.key == [44] && (front || !r.head?.any (·.isM))) then [] else i :: cond front r
  let rec places : Option Item → Items → List Nat
    | _, [] => []
    | prev, i :: r =>
      let front : Bool := prev.all (·.isIn [[44], [59], [58], w!"that", w!"then", w!"if", w!"and", w!"or", w!"but", w!"so", w!"hence", w!"thus", w!"therefore", w!"also"])
      (if i.key == w!"whenever" && (cond front r).any (fun j => match j with | .mt ts => states ts | _ => false) then [i.pos] else []) ++ places (some i) r
  let body := sentenceBody toks
  let is := items body
  let at_ := places none is
  if at_.isEmpty then toks else
  let asIf : List PTok := toks.map fun t => if !t.math && t.tok == .word w!"whenever" && at_.contains t.pos then { t with tok := .word w!"if" } else t
  match defining, is.reverse with
  | true, .mt b :: w :: .mt a :: j :: r =>
    if j.key == w!"if" && at_ == [w.pos] && isStatement a && isStatement b then flat (r.reverse ++ j :: .mt b :: say w.pos ph!"implies" ++ [.mt a]) ++ toks.drop body.length else asIf
  | _, _ => asIf

/-- The letters that a formula introduces as they stand, each with whether it has an index: `s` of `$s>0$` and `$s,t$`, `a` of `$(a_n)$`,
`$a_1,\dots,a_n$` and `$a_0>0$`, `f` of `$f\colon A\to B$`. Not the `c` of `$c(n)>0$`. -/
def namedAlone (ts : List PTok) : List (Codes × Bool) :=
  match sequenceLetter ts with
  | some x => [(x, true)]
  | none =>
    let b := bodyOf ts
    let indexed (v : Codes) : Bool := (b.zip (b.drop 1)).any fun (x, y) => symKey x == v && y.tok == .msym 95
    let ls := headLetters ts
    let rec parts : Nat → List PTok → List (List PTok)
      | 0, p => [p]
      | f + 1, p => match splitTop isRelTok p with
        | some (l, _, r) => l :: parts f r
        | none => [p]
    let alone : List Codes := if isSignature ts || (mapName ts).isSome then ls else (parts (b.length + 1) b).flatMap fun p => (listedIn p).getD []
    (ls.filter alone.contains).map fun v => (v, indexed v)

/-- The letters in the subscripts of a formula. -/
def subscriptLetters (ts : List PTok) : List Codes :=
  let rec go : Nat → List PTok → List Codes
    | f + 1, t :: r =>
      if t.tok != .msym 95 then go f r else
      match r with
      | u :: r' => if u.tok == .lbrace then lettersIn [fm 0 (r'.takeWhile (·.tok != .rbrace))] ++ go f r' else (if (symKey u).isEmpty then [] else [symKey u]) ++ go f r'
      | [] => []
    | _, _ => []
  go (ts.length + 1) (bodyOf ts)

/-- Whether a list of letters goes on behind the letters `new` that a phrase introduces (`for all $x$, $y$ and $z$, $A$`): not where the next formula is
the statement of the sentence or its subject (`for all $x$, $y\ge0$.`, `for all $n\ge3$, $C_n$ is connected`), or has one of the letters as its index. -/
def listGoesOn (new : List Codes) (r : Items) : Bool :=
  let sep (i : Item) : Bool := i.isIn [[44], w!"and", w!"or"]
  let rec run : Nat → Items → List (List PTok) × Items
    | f + 1, s :: .mt ts :: r =>
      if sep s && !(namedAlone ts).isEmpty then (match run f r with | (l, rest) => (ts :: l, rest)) else ([], s :: .mt ts :: r)
    | f + 1, s :: s' :: .mt ts :: r =>
      if sep s && sep s' && !(namedAlone ts).isEmpty then (match run f r with | (l, rest) => (ts :: l, rest)) else ([], s :: s' :: .mt ts :: r)
    | _, r => ([], r)
  let (l, rest) := run (r.length + 1) r
  let verb : Bool := rest.head?.any (·.isIn verbWords)
  let l := if verb then l.dropLast else l
  !l.isEmpty && !(l.head?.any fun ts => (subscriptLetters ts).any new.contains) && (verb || rest.any fun i => match i with | .mt _ => true | _ => false)

/-- The letters that a piece of a sentence names (`namedAlone`): its number, and whether they hold in the whole sentence (`$s(s+1)\ge0$ for every
$s>0$`) or from there on. `asked`: a condition names them by a relation alone (`if $s>0$`), and nothing says what they are. `again`: they are others
than the letters in force (`let $s>0$`, `for every $s$`); a condition (`if $s$ is an integer`) and a relation after `for`, `where` or `given` speak of
those. The other marks are for a letter that is itself a notation (`$M$`, `$a_1$`). `own`: the words say that there is such an object (`there is a
number $M$`). `said`: a noun after `let` says what the new object is (`let $M$ be a number`). `closed`: there is no other letter in the piece (`let
$a_1>0$`), so that it states no condition on a notation without letters. `cond`: the piece stands in a condition. `noun`: words say what the letter is
(`if $s$ is an integer`, `every integer $s$`). `exist`: it stands behind `there is`. -/
structure New where
  place : Nat
  whole : Bool
  asked : Bool
  again : Bool
  own : Bool
  said : Bool
  closed : Bool
  letters : List (Codes × Bool)
  cond : Bool := false
  noun : Bool := false
  exist : Bool := false

/-- Where a sentence stands (`introducedIn`). `q`: the words behind an ending word, where a phrase has begun; `whole`: as in `New`; `cond`: in a
condition; `sign`: after `let`, where `=` defines; `list`: directly behind a letter that the phrase names; `noun`: a noun has said what that one is;
`one`: the phrase is about one object (`every graph`); `there`: before the verb of `there is`; `exist`: behind it; `soft`: a relation may be a condition
on the letter in force; `weak`: an article alone names the object (`at most a constant $c$`). -/
structure NewAt where
  q : Option (Option (List Codes)) := none
  whole : Bool := false
  cond : Bool := false
  sign : Bool := false
  list : Bool := false
  noun : Bool := false
  one : Bool := false
  there : Bool := false
  exist : Bool := false
  soft : Bool := false
  weak : Bool := false

/-- The letters that a sentence names: after `let` and words like it, as the variable of a phrase (`every real number $s$`, `there is a number $s$`), as
the subject of a condition, and as the argument of a function that the sentence defines (`$g(s)\coloneqq s+1$`). Not the name behind `its norm there is
$c$`: there `there` says where. -/
def introducedIn (is : Items) : List New :=
  let verbs : List Codes := [w!"let", w!"define", w!"set", w!"put", w!"where"]
  let choices : List Codes := [w!"given", w!"fix", w!"consider", w!"choose", w!"take", w!"pick"]
  let articles : List Codes := [w!"a", w!"an", w!"two", w!"three"]
  let phrases : List Codes := [w!"every", w!"each", w!"all", w!"any", w!"some", w!"no"] ++ articles ++ choices
  let conds : List Codes := [w!"if", w!"when", w!"whenever", w!"suppose", w!"assume", w!"provided"]
  let exists_ : List Codes := [w!"is", w!"are", w!"exists", w!"exist"]
  -- (a formula behind such a word is none that the phrase introduces, `every subgroup of $G$`; but `every pair of real numbers $s$ and $t$`)
  let ends : List Codes := [w!"of", w!"in", w!"on", w!"over", w!"from", w!"to", w!"with", w!"by", w!"at", w!"between", w!"than", w!"into", w!"onto",
    w!"through", w!"modulo", w!"under", w!"containing", w!"dividing", w!"within", w!"inside", w!"above", w!"below", w!"near", w!"around", w!"about",
    w!"is", w!"are", w!"has", w!"have", w!"be", w!"the", w!"its", w!"contains", w!"contain", w!"equals", w!"equal", w!"satisfies", w!"satisfy",
    w!"divides", w!"divide", w!"lies", w!"lie", w!"belongs", w!"belong", w!"such", w!"which", w!"denote", w!"then", w!"so", w!"whose", w!"satisfying",
    w!"as", w!"but", w!"while", w!"whereas", w!"because", w!"since", w!"hence", w!"thus", w!"therefore"]
  let plural (w : Codes) : Bool := w.getLast? == some 115 && ![w!"ss", w!"us", w!"is"].contains (w.drop (w.length - 2))
  -- (a word that may say what an object is)
  let isNoun (w : Codes) : Bool := !(ends ++ verbs ++ phrases ++ conds ++ [w!"for", w!"and", w!"or", w!"that", w!"there", w!"also", w!"now", w!"further",
    w!"moreover", w!"exists", w!"exist", w!"we", w!"it", w!"one", w!"this", w!"only", w!"both", w!"hold", w!"holds"]).contains w
  -- (`if $s$ is a positive real number`, `if $s$ and $t$ are integers`, `where $s$ is a real number`: the words say what the letter is, as `let` does)
  let noun (r : Items) : Bool :=
    let r := r.dropWhile fun i => match i with | .mt _ => true | i => i.isIn [[44], w!"and"]
    (starts ph!"is" r && (r[1]?).any (·.isIn [w!"a", w!"an"])) || (starts ph!"are" r &&
      ((r.drop 1).takeWhile fun i => match i with | .wd .. => !ends.contains i.key | _ => false).getLast?.any fun i => plural i.key)
  -- (what follows a formula says by a noun what its letter is: `$s$ a number`, `$s$ be a number`, `$s$ and $t$ be numbers`, and after `let`
  -- `$s$ and $t$ real numbers`)
  let nounAfter (lets : Bool) (r : Items) : Bool := r.head?.any (·.isIn [w!"a", w!"an", w!"another"]) ||
    (r.dropWhile fun i => match i with | .mt _ => true | i => i.isIn [[44], w!"and"]).head?.any (·.isIn [w!"be", w!"denote", w!"stand"]) ||
    (lets && match r.dropWhile fun i => match i with | .mt _ => true | i => i.isIn [w!"and"] with
      | .wd w _ :: _ => isNoun w
      | _ => false)
  -- (`a`: the pieces before `there`, which end with the subject of a clause, `and its norm`, `the norm of $T$`; `r`: a name of which nothing is said)
  let saysWhere (a r : Items) : Bool :=
    let named : Bool := match r with
      | v :: .mt ts :: rest => v.isIn [w!"is", w!"are"] && !isStatement ts && rest.head?.all (·.isIn [[44], [46], [59], w!"and", w!"but", w!"because", w!"since"])
      | _ => false
    let back := match a.reverse with
      | .mt x :: o :: more => if o.isIn [w!"of"] then more else .mt x :: o :: more
      | back => back
    let word (i : Item) : Bool := match i with | .wd w _ => isNoun w | _ => false
    named && (List.range 3).any fun k => (back[k]?).isSome && (back.take (k + 1)).all word && (back[k + 1]?).any (·.isIn [w!"its", w!"their", w!"the"]) &&
      (back[k + 2]?).all (·.isIn [[44], [59], w!"and", w!"but", w!"then", w!"that", w!"so", w!"hence", w!"thus", w!"therefore", w!"since", w!"because", w!"while"])
  -- (the last of the words `ws` before the piece `k`; `there` with its verb)
  let words : List (Nat × Codes) := is.zipIdx.filterMap fun (i, j) => match i with
    | .wd w _ => if w == w!"there" && (saysWhere (is.take j) (is.drop (j + 1)) || !((is.drop (j + 1)).take 2).any (·.isIn exists_)) then none else some (j, w)
    | _ => none
  let last (k : Nat) (ws : List Codes) : Codes := ((words.reverse.find? fun (j, w) => j < k && ws.contains w).map (·.2)).getD []
  let inCondition (k : Nat) : Bool := conds.contains (last k (conds ++ verbs ++ [w!"then", w!"there"]))
  -- (the words before the piece introduce objects, and state nothing of them yet)
  let lets (k : Nat) : Bool := (verbs ++ choices ++ [w!"there"]).contains (last k (verbs ++ choices ++ conds ++ [w!"there", w!"then", w!"that", w!"such",
    w!"with", w!"satisfying", w!"which", w!"whose", w!"so", w!"has", w!"have", w!"for"]))
  -- (the piece `ts` with the letters `vs`, at the place `k`, in front of `r`; and whether a noun says what they are)
  let named (k : Nat) (at_ : NewAt) (ts : List PTok) (r : Items) (vs : List (Codes × Bool)) : New × Bool :=
    let sequence : Bool := (sequenceLetter ts).isSome || (is.take k).getLast?.any (·.isIn [w!"sequence"]) || (r.head?.any (·.isIn [w!"be"]) &&
      ((r.drop 1).takeWhile fun i => match i with | .wd w _ => !ends.contains w | _ => false).any (·.isIn [w!"sequence"]))
    let row : Bool := sequence || ts.any fun t => [Tok.cmd w!"dots", .cmd w!"ldots", .cmd w!"cdots", .cmd w!"dotsc"].contains t.tok
    let fixed : Bool := row || (subscriptLetters ts).isEmpty
    let before : Bool := match (is.take k).getLast? with | some (.wd w _) => isNoun w | _ => false
    let behind : Bool := noun r || nounAfter (lets k) r
    let said : Bool := (at_.list && at_.noun && !at_.one) || before || behind
    ({ place := k, whole := at_.whole, letters := vs
       asked := at_.cond && !said && !(relsOf ts).contains (.cmd w!"in")
       again := !at_.cond && (said || at_.exist || !at_.soft)
       own := at_.exist && fixed
       cond := at_.cond, noun := said, exist := at_.exist
       said := behind && !at_.cond && lets k
       -- (`for every number $x$ and $a_3>5$`: a second range, or a second claim)
       closed := fixed && !at_.weak && (if at_.cond then sequence && said else said || (isStatement ts && (!at_.list || lets k))) &&
         (row || (letters ts).all fun v => vs.any (·.1 == v)) }, said)
  let params (sign : Bool) (ts : List PTok) : List (Codes × Bool) :=
    match splitTop (fun t => t == .cmd w!"coloneqq" || (sign && t == .msym 61)) (bodyOf ts) with
    | some (l, _, _) => (match defHead l with
      | some h => h.args.map fun t => (symKey ⟨t, 0, true⟩, false)
      | none => [])
    | none => []
  let rec go : Nat → NewAt → Items → List New
    | _, _, [] => []
    | k, s, .mt ts :: r =>
      -- (`every $n$-dimensional subspace $V$`, `for $\lambda$-almost every $t$`: the letter before a hyphen is none that the phrase introduces)
      let hyphen : Bool := r.head?.any (·.isIn [[45]])
      let binds : Bool := !hyphen && (s.list || match s.q with
        | some none => true
        | some (some ws) => ws.getLast?.any plural
        | none => false)
      let vs := if binds then namedAlone ts else []
      let args := params s.sign ts
      -- (`every integer $n$, $C_n\le4^n$`: one letter, and then the claim)
      let one : Bool := ((is.take k).reverse.takeWhile fun i => match i with | .mt _ => false | _ => true).any (·.isIn [w!"every", w!"each", w!"a", w!"an"])
      let more : Bool := !(vs ++ args).isEmpty && match r.head? with
        | some i => if i.isIn [[44]] then s.sign || (!one && listGoesOn ((vs ++ args).map (·.1)) r) else i.isIn [w!"and", w!"or"]
        | none => false
      let new := named k s ts r vs
      (if vs.isEmpty then [] else [new.1]) ++ (if args.isEmpty then [] else [{ new.1 with whole := false, asked := false, again := true, own := true, letters := args }]) ++
        go (k + 1) { s with q := if hyphen then s.q else none, sign := s.sign && more, list := more, noun := new.2, there := false, exist := s.exist && (more || hyphen) } r
    | k, s, i :: r =>
      let w := i.key
      let begun : Bool := s.q == some none
      let off : NewAt := { whole := s.whole, cond := s.cond }
      let joins : Bool := i.isIn [[44], w!"and", w!"or"] && r.head?.any (·.isM)
      -- (`one of the two numbers $s$ and $t$`)
      let definite : Bool := (is.take k).getLast?.any (·.isIn [w!"the", w!"these", w!"those", w!"its", w!"their"])
      if s.list && i.isIn [[44], w!"and", w!"or"] then go (k + 1) { s with q := none, there := false } r
      -- (`if $n$ is even and $s>0$`, `suppose that $n$ is even and that $s>0$`)
      else if (joins || (w == w!"that" && r.head?.any (·.isM))) && inCondition k then go (k + 1) { q := some none, whole := true, cond := true } r
      -- (`let $n$ be an integer and $s>0$`, `let $s$ be a number and $t$ a divisor of $s$`; not `$s$ is a number and $t$ is odd`)
      else if joins then
        let goes : Bool := match r with
          | .mt ts :: r' => if lets k then isStatement ts || nounAfter true r' else begun && nounAfter false r'
          | _ => false
        go (k + 1) (if goes then { s with q := some none, soft := true } else off) r
      else if w == w!"there" then go (k + 1) (if saysWhere (is.take k) r then off else { there := true }) r
      else if s.there && exists_.contains w then go (k + 1) { q := some none, exist := true } r
      else if w == w!"where" then go (k + 1) { q := some none, whole := true, sign := true, soft := true } r
      else if verbs.contains w then go (k + 1) { q := some none, sign := true } r
      else if phrases.contains w && !definite then
        let exist : Bool := (begun || s.list) && s.exist
        go (k + 1) { q := some none, whole := begun && s.whole, sign := begun && s.sign, one := [w!"every", w!"each", w!"a", w!"an"].contains w, exist
                     soft := [w!"given", w!"consider"].contains w, weak := articles.contains w && !exist && !lets k } r
      else if w == w!"for" then go (k + 1) { q := some none, whole := true, soft := true } r
      else if conds.contains w then go (k + 1) { q := some none, whole := true, cond := true } r
      else if ends.contains w then go (k + 1) { off with q := if s.q.isSome && w == w!"of" then some (some []) else none } r
      else match i with
        | .wd .. =>
          -- (`a number exceeding $s$`, `every graph uses $s$ colors`: the letter is the object of a verb, and none that the phrase introduces)
          let verb : Bool := r.head?.any (·.isM) && (Grammar.objectWord w || (s.one && plural w))
          go (k + 1) { s with q := if verb then none else s.q.map fun ws => ws.map (· ++ [w]), list := false } r
        | _ => go (k + 1) (if i.isIn [[45]] then { s with sign := false, list := false } else off) r
  go 0 {} is

/-- The names with a number as index in a formula, `K_1` of `$0<K_1<2$`. -/
def numbered (ts : List PTok) : List Codes :=
  let rec go : Nat → List PTok → List Codes
    | f + 1, t :: u :: r =>
      let k := symKey t
      if u.tok != .msym 95 || k.isEmpty then go f (u :: r) else
      let g : List PTok := match r with
        | o :: r' => if o.tok == .lbrace then r'.takeWhile (·.tok != .rbrace) else [o]
        | [] => []
      let digits : Codes := g.filterMap fun (t : PTok) => match t.tok with | .mnum d => some (48 + d) | _ => none
      (if !g.isEmpty && digits.length == g.length then [k ++ [95] ++ digits] else []) ++ go f (u :: r)
    | _, _ => []
  (go (ts.length + 1) (bodyOf ts)).eraseDups

/-- The letters that the formulas of a sentence write, and their names with a number as index. -/
def writtenNames (is : Items) : List Codes :=
  (is.flatMap fun i => match i with | .mt ts => letters ts ++ numbered ts | _ => []).eraseDups

/-- The names of the letters `vs` in the formula that introduces them (`New.letters`): `x`, and `K_1` for a `K` with the index `1`. Where the letter stands in
front of the first relation, these are its names there: `n` of `$n\ge n_0$`. -/
def newNames (ts : List PTok) (vs : List (Codes × Bool)) : List Codes :=
  let front : List PTok := match splitTop isRelTok (bodyOf ts) with | some (l, _, _) => formulaOf 0 l | none => ts
  let b := bodyOf front
  vs.flatMap fun (v, sub) =>
    let named (ts : List PTok) : List Codes := (numbered ts).filter fun n => (v ++ [95]).isPrefixOf n
    let bare : Bool := (b.zip (b.drop 1 ++ [⟨.msym 46, 0, true⟩])).any fun (x, y) => symKey x == v && y.tok != .msym 95
    if !sub then [v] else match (if bare then [v] else []) ++ named front with
      | [] => match named ts with
        | [] => [v]
        | ns => ns
      | ns => ns

/-- The letters behind the signs `signs` (`\forall`, `\exists`) of a formula. -/
def quantifiedIn (signs : List Codes) (ts : List PTok) : List Codes :=
  -- (`on`: the next letter is one of them)
  let rec go : Nat → Bool → List PTok → List Codes
    | 0, _, _ => []
    | _, _, [] => []
    | f + 1, on, t :: r =>
      if signs.any (t.tok == .cmd ·) then go f true r else
      if !on then go f false r else
      match letterAt (t :: r) with
      | some (k, r') =>
        let rest : List PTok := match r' with
          | u :: more => if u.tok == .msym 95 then ((takeGroup more).map (·.2)).getD more else r'
          | [] => []
        let more : Bool := rest.head?.any fun (t : PTok) => t.tok == .msym 44
        k :: go f more (if more then rest.drop 1 else rest)
      | none => go f false r
  let ks := go (ts.length + 1) false ts
  if ks.isEmpty then [] else newNames ts (ks.map (·, true))

/-- The letters that a sentence introduces, whatever the sentences before it call so: behind a word such as `every`, `given` or `there is`, with a noun (`a real
number $x$`, `if $x$ is an integer`), behind `let` or a word like it with a set, a value or words that say more than a relation (`let $x\in A$`, `put $x=2$`, `fix
$x>0$ with …`), with a signature, as the argument or the index of what the sentence defines, as the index of a sequence that it introduces, and behind `\forall` and
`\exists`. A relation alone says nothing of what the letter is: `x` of `suppose that $x<1$`, of `for $x>0$` and of `Let $x<1$.`, and neither does an adjective
(`Let $x$ be odd.`). `bounds`: `Let $x>0$.` does, too: so it is where the letter of an earlier sentence holds in that sentence alone (`There is an $x>0$ with $x^2=2$.`). `beside`: the letters of
the formula at a place that the noun in front of it is not said of (`x` of `for all primes $p\le x$`). -/
def madeNew (is : Items) (bounds : Bool := false) (beside : Nat → Codes → Bool := fun _ _ => false) : List Codes :=
  let choices : List Codes := [w!"let", w!"set", w!"put", w!"define", w!"fix", w!"choose", w!"take", w!"pick", w!"consider"]
  let leads : List Codes := choices ++ [w!"given", w!"every", w!"each", w!"all", w!"any", w!"some", w!"no", w!"there", w!"for", w!"where", w!"if", w!"when",
    w!"whenever", w!"suppose", w!"assume", w!"provided", w!"with", w!"satisfying", w!"that"]
  let lead (k : Nat) : Codes := ((is.take k).reverse.find? (·.isIn leads)).elim [] (·.key)
  let formula (k : Nat) : List PTok := match is[k]? with | some (.mt ts) => ts | _ => []
  let ends (i : Item) : Bool := match i with | .ot _ => !i.isIn [[45]] | i => i.isIn [w!"and", w!"or", w!"then", w!"but"]
  let relation (t : Tok) : Bool := isBound t || t == .cmd w!"ne" || t == .cmd w!"neq"
  -- (`let $x<1$`, `let $x$ be odd`: what stands behind the formula says no more)
  let adjectives : List Codes := [w!"odd", w!"even", w!"prime", w!"composite", w!"positive", w!"negative", w!"nonnegative", w!"nonpositive", w!"nonzero", w!"strictly",
    w!"irrational", w!"rational", w!"and", w!"not"]
  let behind (k : Nat) : Items := (is.drop (k + 1)).dropWhile fun i => match i with | .mt _ => true | i => i.isIn [[44], w!"and"]
  let alone (k : Nat) : Bool :=
    let rest := behind k
    if rest.head?.any (·.isIn [w!"be"]) then
      let words := (rest.drop 1).takeWhile (·.isIn adjectives)
      !words.isEmpty && ((rest.drop (words.length + 1)).head?).all fun i => ends i || i.isIn [w!"with", w!"such", w!"satisfying", w!"where"]
    else (relsOf (formula k)).all relation && (is[k + 1]?).all ends
  -- (`for $k=1,\ldots,n$`, `for $k\in\{1,\ldots,n\}$`, `for $x\in A$`, `for $F\subseteq E$`, `for $1\le k\le n$`: what the letter is. The few values of
  -- `for $x\in\{0,1\}$` are a condition)
  let values (x : New) : Bool :=
    let ts := bodyOf (formula x.place)
    let dots : Bool := ts.any fun t => [Tok.cmd w!"dots", .cmd w!"ldots", .cmd w!"cdots", .cmd w!"dotsc"].contains t.tok
    match relsOf (formula x.place) with
    | [r] =>
      let set := (ts.dropWhile (·.tok != r)).drop 1
      let few : Bool := set.head?.any (·.tok == .csym 123) && !set.any fun t => [Tok.msym 58, .msym 124, .cmd w!"mid", .cmd w!"colon"].contains t.tok
      (dots && r == .msym 61) || ([Tok.cmd w!"in", .cmd w!"subseteq", .cmd w!"subset", .cmd w!"subsetneq"].contains r && (dots || !few))
    | [r, s] => isBound r && isBound s && x.letters.all fun v => Math.isIndexLetter v.1
    | _ => false
  let new (x : New) : Bool :=
    let l := lead x.place
    if choices.contains l then !alone x.place || (bounds && l == w!"let" && !(relsOf (formula x.place)).isEmpty) || (x.noun && !(behind x.place).head?.any (·.isIn [w!"be"])) else
      x.noun || (!x.cond && (x.again || l == w!"given" || (l == w!"for" && values x) || (l == w!"where" && !(relsOf (formula x.place)).all relation)))
  let phrases := introducedIn is
  let named : List Codes := phrases.flatMap fun x => if new x then
    let own := x.letters.filter fun v => !beside x.place v.1
    own.map (·.1) ++ newNames (formula x.place) own else []
  -- (`For $k\ge1$, let $b_k$ be the largest divisor of $k$.`)
  let indices : List Codes := phrases.flatMap fun x => if x.cond || lead x.place != w!"for" then [] else x.letters.map (·.1)
  let ofFamilies : List Codes := phrases.flatMap fun x => if choices.contains (lead x.place) && new x then (subscriptLetters (formula x.place)).filter indices.contains else []
  -- (`let $x=2$`, `for $n\ge1$ let $a_n=\frac1n$`, `$f(x)\coloneqq x+1$`)
  let defined : List Codes := (List.range is.length).flatMap fun k =>
    let ts := formula k
    let byLet : Bool := choices.contains (lead k) || lead k == w!"where"
    (partsTop (·.tok == .msym 44) 0 [] (bodyOf ts)).flatMap fun p => match splitTop (fun t => t == .cmd w!"coloneqq" || (byLet && t == .msym 61)) p with
      | some (l, _, _) => (match defHead l with
        | some h => (letterAt l).elim [] (fun x => [x.1]) ++ numbered (formulaOf 0 l) ++ lettersIn [fm 0 h.sub] ++ h.args.map fun t => symKey ⟨t, 0, true⟩
        | none => [])
      | none => []
  -- (`for $k=1,\ldots,n$`, `for $k=1,2,3$`)
  let listed : List Codes := (List.range is.length).flatMap fun k => if lead k != w!"for" then [] else
    match splitTop (· == .msym 61) (bodyOf (formula k)) with
    | some (l, _, r) => if (partsTop (·.tok == .msym 44) 0 [] r).length > 1 then (partsTop (·.tok == .msym 44) 0 [] l).filterMap fun p => (letterAt p).map (·.1) else []
    | none => []
  let inFormulas : List Codes := is.flatMap fun i => match i with
    | .mt ts => quantifiedIn [w!"forall", w!"exists"] ts ++ (if (sequenceLetter ts).isSome then subscriptLetters ts else [])
    | _ => []
  (named ++ ofFamilies ++ defined ++ listed ++ inFormulas ++ signatureLetters is).eraseDups

/-- The letters of the objects that a sentence says there are, by its words: `c` of `there is a constant $c>0$ such that …`, `n_0` of `… for some $n_0$`. -/
def existingNames (is : Items) : List Codes :=
  let some_ (k : Nat) : Bool := ((is.take k).reverse.find? (·.isIn [w!"every", w!"each", w!"all", w!"any", w!"some", w!"no", w!"let", w!"for", w!"if", w!"there"])).any
    (·.isIn [w!"some"])
  let no (k : Nat) : Bool := ((is.take k).reverse.takeWhile (!·.isIn [w!"there"])).any (·.isIn [w!"no"])
  ((introducedIn is).flatMap fun x =>
    let ts := match is[x.place]? with | some (.mt ts) => ts | _ => []
    if (x.exist && !no x.place) || some_ x.place then newNames ts x.letters else []).eraseDups

/-- The letters that a sentence names outside of its conditions, with a phrase, a range or `let`: `c` of `Let $c>0$.` and of `for $c>0$`. -/
def rangedNames (is : Items) : List Codes :=
  ((introducedIn is).flatMap fun x => if x.cond then [] else
    match is[x.place]? with | some (.mt ts) => newNames ts x.letters | _ => []).eraseDups

/-- What a sentence states, without the phrases and conditions in front of it: `$r_k\le r_1^k$` of `For every copula $C$ and every $k\ge1$, $r_k\le r_1^k$.`
Of `Let …` and `Suppose …`, what stands behind `then`. -/
def statementOf (is : Items) : Items :=
  let body := is.dropWhile fun i => i.isIn [[44], w!"now", w!"next", w!"then", w!"moreover", w!"furthermore", w!"finally", w!"also", w!"hence", w!"thus",
    w!"therefore", w!"consequently", w!"in", w!"particular", w!"addition"]
  if body.head?.any (·.isIn [w!"let", w!"fix", w!"suppose", w!"assume", w!"consider", w!"choose", w!"take", w!"pick"]) then
    (body.dropWhile fun i => !i.isIn [w!"then"]).drop 1
  else (front 8 body).2

/-- The letters that the sentences `iss` introduce and that no statement among them names: `C` of `For every copula $C$ and every integer $k\ge1$, we have
$r_k\le r_1^k$.` The words that introduce such a letter say something only if a notation of the article is about it. -/
def onlyIntroduced (iss : List Items) : List Codes :=
  let one (is : Items) : List Codes × List Codes :=
    let new := introducedIn is
    let said := statementOf is
    let start := is.length - said.length
    let named := said.zipIdx.flatMap fun (i, k) => match i with
      | .mt ts => (letters ts).filter fun v => !new.any fun x => x.place == start + k && x.letters.any (·.1 == v)
      | _ => []
    (new.flatMap fun x => x.letters.map (·.1), named)
  let all := iss.map one
  let named := all.flatMap (·.2)
  ((all.flatMap (·.1)).filter fun v => !named.contains v).eraseDups

/-- The tokens up to the `\}` that closes a set. -/
def untilClosed : Nat → List PTok → List PTok
  | _, [] => []
  | d, t :: r =>
    if t.tok == .csym 125 then (if d == 0 then [] else t :: untilClosed (d - 1) r)
    else t :: untilClosed (if t.tok == .csym 123 then d + 1 else d) r

/-- The letters that a set binds (its tokens without the braces): `x` and `z` of `(x,z)\in[0,1]^2:z=T(x)`, `x` of `f(x):x\in A`. -/
def boundInSet (c : List PTok) : List Codes :=
  let head (ts : List PTok) : List Codes := lettersIn [fm 0 (ts.takeWhile (!isRelTok ·.tok))]
  match splitTop (fun t => t == .msym 58 || t == .msym 124 || t == .cmd w!"mid" || t == .cmd w!"colon") c with
  | some (h, _, cond) => if hasTopRel h || (singles (formulaOf 0 h)).isSome then head h else head cond
  | none => []

/-- The letters that the sets of a formula bind and that stand nowhere else in it: `x` and `z` of `K\subseteq\{(x,z)\in[0,1]^2:z=T(x)\}`. -/
def setLetters (ts : List PTok) : List Codes :=
  -- (the letters that the sets bind, and the other ones)
  let rec go : Nat → List PTok → List Codes × List Codes
    | 0, _ | _, [] => ([], [])
    | f + 1, t :: rest =>
      if t.tok != .csym 123 then
        let (own, free) := go f rest
        (own, letters (formulaOf 0 [t]) ++ free)
      else
        let c := untilClosed 0 rest
        let bs := boundInSet c
        let (own, free) := go f (rest.drop (c.length + 1))
        (bs ++ own, (letters (formulaOf 0 c)).filter (!bs.contains ·) ++ free)
  let (own, free) := go (ts.length + 1) (bodyOf ts)
  own.filter (!free.contains ·)

/-- The words after which a phrase introduces its letter. After `there` also `is` and `exists` (`there is $x$`, `there also exists $x$`; not
`$y$ is far from $x$`). -/
def phraseWords : List Codes := [w!"all", w!"every", w!"each", w!"any", w!"some",
  w!"let", w!"fix", w!"choose", w!"pick", w!"take", w!"given", w!"no"]

/-- The words of a phrase whose object is another one: `every subgroup of $G$`, `every group of order $n$`, `Every open set contains $x$.` A letter behind
them is none that `every` introduces. The letter stands behind its noun (`every set of real numbers $A$`, `every subgroup of a finite group $G$`). -/
def usingWords : List Codes := [w!"of", w!"in", w!"on", w!"over", w!"from", w!"to", w!"with", w!"by", w!"at", w!"between", w!"than", w!"into", w!"onto",
  w!"through", w!"modulo", w!"under", w!"containing", w!"dividing", w!"within", w!"inside", w!"above", w!"below", w!"near", w!"around", w!"about",
  w!"is", w!"are", w!"has", w!"have", w!"contains", w!"contain", w!"equals", w!"equal", w!"exceeds", w!"exceed", w!"divides", w!"divide", w!"meets",
  w!"meet", w!"intersects", w!"intersect", w!"lies", w!"lie", w!"belongs", w!"belong", w!"satisfies", w!"satisfy", w!"admits", w!"admit", w!"includes",
  w!"include", w!"commutes", w!"commute", w!"attains", w!"attain", w!"takes", w!"separates", w!"generates"]

/-- Where a sentence stands in a phrase: nowhere (`none`), or after a word such as `every`, with the last of `usingWords` behind it (`[]`: none), and the
words since. -/
abbrev InPhrase := Option (Codes × List Codes)

/-- The place after the word `w`; `last`: the word before it, `there`: the sentence has said `there`. -/
def InPhrase.next (q : InPhrase) (there : Bool) (last w : Codes) : InPhrase :=
  if phraseWords.contains w || (there && [w!"is", w!"are", w!"exists", w!"exist"].contains w) then some ([], []) else match q with
    | none => none
    -- (`for all values of $x$`, `for every choice of $x\in A$`)
    | some (p, ws) => if usingWords.contains w && ![w!"value", w!"values", w!"choice", w!"choices"].contains last then some (w, [])
      else some (p, if p.isEmpty then [] else ws ++ [w])

/-- Whether the phrase introduces the letters of a formula that stands here. -/
def InPhrase.binds (q : InPhrase) : Bool :=
  let plural (w : Codes) : Bool := w.getLast? == some 115 && ![w!"ss", w!"us", w!"is"].contains (w.drop (w.length - 2))
  match q with
  | none => false
  | some ([], _) => true
  | some (_, []) => false
  | some (p, h :: t) => h == w!"a" || h == w!"an" ||
    (p == w!"of" && ![w!"the", w!"these", w!"those", w!"its"].contains h && plural ((h :: t).getLast?.getD []))

/-- The formulas that name the objects of the phrases of a statement, `$A$` in `every finite set $A$ satisfies $x^2>0$`, each with whether a noun says
what the object is. -/
def phraseFormulas (is : Items) : List (List PTok × Bool) :=
  let empty : List Codes := phraseWords ++ [w!"there", w!"is", w!"are", w!"exists", w!"exist", w!"also", w!"always", w!"other", w!"both", w!"then"]
  -- (`noun`: a word that says what the letter is stands since the word of the phrase)
  let rec go : Nat → Bool → InPhrase → Bool → Codes → Items → List (List PTok × Bool)
    | 0, _, _, _, _, _ => []
    | _ + 1, _, _, _, _, [] => []
    | f + 1, there, q, noun, last, i :: rest => match i with
      | .mt ts =>
        -- (`every real $n\times n$ matrix $A$`, `every $p$-group $G$`: the letter comes later)
        let size : Bool := (bodyOf ts).any (·.tok == .cmd w!"times") || rest.head?.any (·.isIn [[45]])
        (if q.binds && !size then [(ts, noun)] else []) ++
          go f false (if size && q.binds then q else none) (noun && size && q.binds) [] rest
      | .wd .. => go f (there || i.key == w!"there") (q.next there last i.key) (!phraseWords.contains i.key && (noun || !empty.contains i.key)) i.key rest
      | .ot _ => if i.isIn [[45]] then go f there q noun last rest else go f false none false [] rest
  go (is.length + 1) false none false [] is

/-- The letters that the phrases of a statement introduce, `A` in `every finite set $A$ satisfies $x^2>0$`, whether or not a letter of this name is
in force; each with whether the phrase says what it is, by a noun or a set (`for every integer $a>1$`, `for all $a\in A$`; not `for every $a>1$`). -/
def phraseParts (is : Items) : List (Codes × Bool) :=
  -- (the end of a list stands below a letter: `for all $b_1,\ldots,b_n\in\mathbb{R}$` does not say what `n` is)
  let below (ts : List PTok) (v : Codes) : Bool := (subscriptLetters ts).contains v && !(namedAlone ts).any (·.1 == v)
  let sets (t : PTok) : Bool := match t.tok with
    | .cmd c => [w!"in", w!"subseteq", w!"subset", w!"subsetneq", w!"colon", w!"leqslant", w!"trianglelefteq"].contains c
    | .msym c => c == 58
    | _ => false
  ((phraseFormulas is).flatMap fun (ts, noun) => (headLetters ts).map fun v => (v, (noun || (bodyOf ts).any sets) && !below ts v)).eraseDups

/-- The letters of `phraseParts`. A range after the statement that names one of them (`for all $x\in A$`) stands under the phrase, and not in front of
the statement. -/
def phraseLetters (is : Items) : List Codes := ((phraseParts is).map (·.1)).eraseDups

/-- `phraseParts`, with the letters of a list behind the first formula: `d` and `e` in `for all divisors $d$ and $e$ of $n$`. A comma alone does not
go on with the phrase (`for every real number $x$, $y$ is …`). -/
def phraseNames (is : Items) : List (Codes × Bool) :=
  let first := phraseParts is
  let rec go : Option Bool → Items → List (Codes × Bool)
    | _, [] => []
    | on, .mt ts :: r =>
      let ls := (singles ts).getD []
      let on := if ls.isEmpty then none else on <|> ls.findSome? fun l => (first.find? (·.1 == l)).map (·.2)
      (match on with | some b => ls.map (·, b) | none => []) ++ go on r
    | on, i :: r =>
      let more : Bool := i.isIn [w!"and"] || (i.key == [44] && (r.dropWhile fun x => x.isM || x.key == [44]).head?.any (·.isIn [w!"and"]))
      go (if more then on else none) r
  (first ++ go none is).eraseDups

/-- The letters that the words of a sentence introduce in front of its clause `, where …`: `x` in `Every real number $x$ satisfies $x^2=1$, where $x=1$.` and `There is $x>0$ with $x^2=1$, where $x=1$.` -/
def introducedBeforeWhere (toks : List PTok) : List Codes :=
  let main := (items (sentenceBody toks)).takeWhile (·.key != w!"where")
  let rec ranges : List Codes → Items → List Codes
    | _, [] => []
    | before, .mt ts :: r =>
      (if [w!"for", w!"all", w!"every", w!"each", w!"any", w!"some"].contains (before.headD []) ||
        (before.drop 1).head? == some w!"there" then headLetters ts else []) ++ ranges ([0] :: before) r
    | before, i :: r => ranges (i.key :: before) r
  (((phraseNames main).map (·.1)) ++ ranges [] main).eraseDups

/-- The letters that a range of a claim only compares its own letter with, and that the sentence names nowhere else: `M` in `$f(x)>0$ for all $x>M$`. Not where a condition or an assumption has the range. -/
def idleBounds (toks : List PTok) : List Codes :=
  let is := items (sentenceBody toks)
  let named (v : Codes) : Nat := (is.filter fun i => match i with | .mt ts => (letters ts).contains v | _ => false).length
  let isBound (t : Tok) : Bool := isLe t || isGe t || t == .msym 60 || t == .msym 62
  let rec sides : List PTok → List PTok → List (List PTok)
    | acc, [] => [acc.reverse]
    | acc, t :: r => if isBound t.tok then acc.reverse :: sides [] r else sides (t :: acc) r
  let words : List Codes := [w!"for", w!"all", w!"every", w!"each", w!"any", w!"real", w!"number", w!"numbers", w!"integer", w!"integers", w!"positive", w!"nonnegative"]
  (List.range is.length).flatMap fun k => match (is[k]? : Option Item) with
    | some (.mt ts) =>
      let back := ((is.take k).reverse).takeWhile fun x => !x.isM && x.key != [44]
      let condition : Bool := (is.take k).any (·.isIn [w!"if", w!"iff", w!"when", w!"whenever", w!"provided", w!"unless", w!"suppose", w!"assume", w!"let", w!"such", w!"with", w!"satisfying", w!"where"])
      if condition || !back.any (·.isIn [w!"for"]) || !(back.takeWhile (!·.isIn [w!"for"])).all (·.isIn words) then [] else
      let parts := sides [] (bodyOf ts)
      let alone := parts.filterMap fun p => match letterAt p with | some (v, []) => some v | _ => none
      if parts.length < 2 || !alone.any (fun v => named v > 1) then [] else alone.filter (named · == 1)
    | _ => []

/-- A bound read from its other side: `<` for `>`, `\le` for `\ge`. -/
def turnedBound (t : Tok) : Option Tok :=
  if t == .msym 60 then some (.msym 62) else if t == .msym 62 then some (.msym 60)
  else if isLe t then some (.cmd w!"ge") else if isGe t then some (.cmd w!"le") else none

/-- `Let $\pi<x$.`: a phrase with a constant in front of a bound and new letters behind it is about these letters, `Let $x>\pi$.` `isConst`: the letters
that are constants; `known`: the letters in force. -/
def constantsBehind (isConst : Codes → Bool) (known : List Codes) (toks : List PTok) : List PTok :=
  let is := items toks
  if !(lettersIn is).any (fun n => isConst n && !known.contains n) then toks else
  let turned (ts : List PTok) : Option (List PTok) := do
    let (l, r, e) ← splitTop isRelTok (bodyOf ts)
    let r' ← turnedBound r.tok
    let (c, []) ← letterAt l | none
    let vs ← singles (formulaOf 0 e)
    if !isConst c || known.contains c || vs.any (fun v => isConst v || known.contains v) then none
    some (formulaOf (((ts.head?).map (·.pos)).getD 0) (e ++ { r with tok := r' } :: l))
  let fs := (phraseFormulas (items (sentenceBody toks))).map (·.1)
  flat (is.map fun i => match i with | .mt ts => if fs.contains ts then ((turned ts).map Item.mt).getD i else i | i => i)

/-- What stands in the brackets that enclose a formula, with the brackets: `(`, `1,2` and `)` of `(1,2)`. Not of `(0,1)\cup(2,3)`. -/
def inBrackets (b : List PTok) : Option (Nat × List PTok × Nat) := do
  let o ← match b.head? with | some ⟨.msym k, _, _⟩ => if k == 40 || k == 91 then some k else none | _ => none
  let c ← match b.getLast? with | some ⟨.msym k, _, _⟩ => if k == 41 || k == 93 then some k else none | _ => none
  -- (the depth after each token but the last)
  let depths := (b.dropLast.foldl (fun (d, ds) t => let s := bracketStep t.tok; let d := d + s.1 - s.2; (d, d :: ds)) ((0, []) : Nat × List Nat)).2
  if depths.contains 0 then none else some (o, (b.drop 1).dropLast, c)

/-- An interval as a formula writes it: its brackets and its two ends. -/
def intervalOf (ts : List PTok) : Option (Nat × List PTok × List PTok × Nat) := do
  let (o, b, c) ← inBrackets (bodyOf ts)
  let (x, _, y) ← splitTop (· == .msym 44) b
  if x.isEmpty || y.isEmpty || (splitTop (· == .msym 44) y).isSome then none else some (o, x, y, c)

/-! ### Cases of equality

`$L\le R$, with equality if and only if $B$.` says the inequality, and when its two sides are equal. The conditions and the ranges of the sentence are those of both, also where
they stand behind the case (`…, provided that $x\ge1$`), and so are those of the inequality where the case has a sentence of its own. -/

/-- A range `q`, `for all real numbers $x$ and $y$,`, in the front `pre`: before the conditions where these name a letter of it (`If $x>0$, then $|x|\le x+y^2$ for all real
numbers $x$ and $y$.`: the `x` of the condition is the one of the range), and behind them otherwise. -/
def withRange (pre q : Items) : Items :=
  let ls := (phraseNames q).map (·.1)
  match cut [ph!"if"] pre with
  | some (a, _, r) => if (lettersIn r).any ls.contains then a ++ q ++ say (posOf r) ph!"if" ++ r else pre ++ q
  | none => pre ++ q

/-- The statement of an inequality: its front, with a binder or a condition from its end, or none if
there is anything else beside the inequality. -/
def inequalityFront (pre a : Items) : Option Items :=
  let a := (after [ph!"we have that", ph!"we have", ph!"the inequality"] a).getD a
  match a with
  | [.mt _] => some pre
  | .mt _ :: r =>
    let r := dropComma r
    match r with
    | .wd f _ :: q :: _ =>
      if f == w!"for" && (q.isM || q.isIn [w!"all", w!"every", w!"each", w!"any"]) && !has [w!"if", w!"when", w!"whenever", w!"there"] r then
        some (withRange pre (r ++ say (posOf r) ph!","))
      else match after conditionWords r with
        | some y => if has [w!"then", w!"only"] y then none else addCond pre y
        | none => none
    | _ => none
  | _ => none

/-- The cases of equality, `r` being what follows `equality holds`: `L=R if and only if B`, `If B, then
L=R`, or, after `only`, `If L=R, then B`. -/
def equalityCase (pre : Items) (eq : Item) (r : Items) : Option Items := do
  let (p, k) ← equalityWords.find? fun (p, _) => starts p r
  let cond := r.drop p.length
  let pos := posOf r
  let last := (p.getLast?).getD []
  -- (`for $x=0$`, `at $x=0$`: a formula)
  if [w!"for", w!"at"].contains last && !(match cond with | [.mt ts] => isStatement ts | _ => false) then none
  if !startsClause cond || has [w!"only", w!"then", w!"iff"] cond then none
  -- (`with equality if $x=0$, and $x^4\ge0$`: the second statement is no part of the condition, as behind `if and only if`; `Compose.read` says what goes together)
  let more : Bool := (cut (consequences ++ [ph!", or"]) cond).isSome
  let said (w : List Codes) : Items := pre ++ say pos ph!"we have" ++ [eq] ++ say pos w ++ cond
  match k with
  | .iff => some (said ph!"if and only if")
  | .when => if more then some (said ph!"if") else (addCond pre cond).map (· ++ [eq])
  | .only => if more then some (said ph!"only if") else (addCond pre [eq]).map (· ++ cond)

/-- What stands behind the case `cond` of an inequality `a` with the front `pre`, and is said of the inequality too: a condition, `…, provided that $x\ge1$`, or a range that
introduces its letters, `… for all real numbers $a$ and $b$`. `some`: the front and the inequality with it (the range stands at the end of the inequality, as in `$x\le x^2$ for
every $x\ge1$, with equality …`), the case without it, and the words that stand behind both statements (`, unless $x<1$`); `some none`: it may be one of the case alone, so a
condition without a comma (`alone`: not where the case is a sentence of its own), or a range of letters that are in force. `none`: it names nothing that the inequality names, and
is a part of the case. -/
def behindCase (c : Ctx) (alone : Bool) (pre a cond : Items) : Option (Option (Items × Items × Items × Items)) :=
  let others : List Codes := [w!"if", w!"iff", w!"then", w!"only", w!"otherwise", w!"when", w!"whenever", w!"unless", w!"provided", [59]]
  let comma (x : Items) : Bool := (x.getLast?).any (·.key == [44])
  match cutLast (ph!"unless" :: conditionWords) cond with
  | some (x, w, y) =>
    if x.isEmpty || !(lettersIn y).any (c.avoid ++ lettersIn (pre ++ a)).contains then none
    else if !(comma x || alone) || !startsClause y || has others (x ++ y) || (behindCondition true y).isNone then some none
    else if w == ph!"unless" then some (some (pre, a, dropCommaEnd x, say (posOf y) ph!", unless" ++ y))
    else some ((addCond pre y).map fun p => (p, a, dropCommaEnd x, []))
  | none => match cutLast [ph!"for all", ph!"for every", ph!"for each", ph!"for any"] cond with
    | some (x, _, y) =>
      let q := cond.drop x.length
      let ls := (phraseNames q).map (·.1)
      let bound := (phraseNames (pre.takeWhile fun i => !i.isIn [w!"if"])).map (·.1)
      if x.isEmpty || !ls.any (lettersIn a).contains then none
      else if (!comma x && ls.any c.avoid.contains) || ls.any bound.contains || opensStatement x y || (clausesOf y).length != 1 || has others y then some none
      else if has [w!"for"] a then some (some (withRange pre (q ++ say (posOf q) ph!","), a, dropCommaEnd x, []))
      else some (some (pre, dropCommaEnd a ++ dropCommaEnd q, dropCommaEnd x, []))
    | none => none

/-- `L\le R, with equality if and only if B`: the inequality, and when its sides are equal. The first value: whether something stands behind the case (`behindCase`), so that no other
step may read the sentence. -/
def equalityCases (c : Ctx) (alone : Bool) (pre b : Items) : Option (Bool × Step) := do
  let (a, link, r) ← cut (equalityLinks ++ strictLinks) b
  let eq ← equalityOf a (strictLinks.contains link)
  let (p, _) ← equalityWords.find? fun (p, _) => starts p r
  let both (pre a r tail : Items) : Step := (do
    let pre' ← inequalityFront pre a
    let e ← equalityCase pre' eq r
    -- (the range at the end of the inequality binds the letters of the condition in front)
    let first := if has [w!"if"] pre && !starts (pre.map (·.key)) pre' then pre' ++ (a.filter (·.isM)).take 1 else pre ++ dropCommaEnd a
    some [first ++ tail, e ++ tail] : Option (List Items)).toList
  match behindCase c alone pre a (r.drop p.length) with
  | none => some (false, both pre a r [])
  | some none => some (true, [])
  | some (some (pre', a', x, tail)) => some (true, both pre' a' (r.take p.length ++ x) tail)

/-- The front of a case of equality in a sentence of its own, `If $a>0$, then equality holds if and only if …`: the one of its inequality, and its own behind it. None where the
two do not go together. -/
def bothFronts (first own : Items) : Option Items :=
  let same : Bool := own.map (·.key) == first.map (·.key) && lettersIn own == lettersIn first
  if own.isEmpty || same then some first else
  if first.isEmpty then some own else
  match own with
  | .wd w _ :: r =>
    if w == w!"if" then
      let cond := dropCommaEnd r.dropLast
      if !(r.getLast?).any (·.key == w!"then") || has ([w!"if", w!"then"] ++ binderWords) cond then none else addCond first cond
    -- (`For $a>0$, equality holds …`, where the inequality has a range for `a`: a condition)
    else match dropCommaEnd r with
      | [.mt ts] => if isStatement ts && (letters ts).any (lettersIn first).contains then addCond first [.mt ts] else some (first ++ own)
      | r => if ((phraseNames r).map (·.1)).any (lettersIn first).contains then none else some (first ++ own)
  | _ => none

/-- `Equality holds if and only if B.` after the sentence of the inequality; `own`: the front of the sentence. -/
def equalitySentence (c : Ctx) (own b : Items) : Step := (do
  let r ← after [ph!"equality holds", ph!"the equality holds", ph!"equality occurs", ph!"equality is attained", ph!"we have equality",
    ph!"there is equality", ph!"equality is achieved"] b
  let (pre, a) := front 4 (items (sentenceBody c.prev))
  -- (what stands behind a case in the sentence of the inequality)
  let (pre, a) ← match cut (equalityLinks ++ strictLinks) a with
    | none => some (pre, a)
    | some (a, _, r) =>
      let p := ((equalityWords.find? fun (p, _) => starts p r).map (·.1.length)).getD 0
      match behindCase { c with avoid := [] } false pre a (r.drop p) with
      | none => some (pre, a)
      | some (some (pre', a', _, [])) => some (pre', a')
      | some _ => none
  let front ← bothFronts (← inequalityFront pre a) own
  let (_, v) ← equalityCases c true front ((a.filter (·.isM)).take 1 ++ say (posOf r) ph!", with equality" ++ r)
  let [[_, e]] := v | none
  some [e] : Option (List Items)).toList

/-! ### Two ranges of one letter -/

/-- The end of a range: a term, of which only its writing is known, and a number in figures (`num / den`) that is added to it, `n` and `-1` of `$k\le n-1$`. -/
structure RangeEnd where
  term : List Tok := []
  num : Int := 0
  den : Nat := 1

namespace RangeEnd

/-- `a ≤ b`, as far as the writing shows it. -/
def le (a b : RangeEnd) : Bool := a.term == b.term && decide (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den)

def lt (a b : RangeEnd) : Bool := a.term == b.term && decide (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den)

end RangeEnd

/-- What a range says of a letter: that it lies above or below an end (`strict`: the end does not belong to the range), that it is this number or another one, that it
is an integer, that it lies in a set or not in it. -/
inductive RangeSide where
  | above (e : RangeEnd) (strict : Bool)
  | below (e : RangeEnd) (strict : Bool)
  | equal (e : RangeEnd)
  | other (e : RangeEnd)
  | integer
  | inSet (s : List Tok)
  | outside (s : List Tok)

/-- A number in figures, `12`, `\frac12`, `1/2`, also with a sign. -/
def figureOf (ts : List PTok) : Option (Int × Nat) :=
  let digits (ts : List PTok) : Option Nat :=
    let ts := unbrace ts
    let ds := ts.filterMap fun t => match t.tok with | .mnum d => some d | _ => none
    if ds.isEmpty || ds.length != ts.length then none else some (ds.foldl (fun n d => n * 10 ^ (Nat.toDigits 10 d).length + d) 0)
  let quotient (a b : List PTok) : Option (Int × Nat) := do
    let a ← digits a
    let b ← digits b
    if b == 0 then none else some (a, b)
  let plain (ts : List PTok) : Option (Int × Nat) := match ts with
    | t :: r =>
      if [Tok.cmd w!"frac", .cmd w!"tfrac", .cmd w!"dfrac"].contains t.tok then do
        let (a, r) ← takeGroup r
        let (b, r) ← takeGroup r
        if r.isEmpty then quotient a b else none
      else match splitTop (· == .msym 47) ts with
        | some (a, _, b) => quotient a b
        | none => (digits ts).map fun n => (Int.ofNat n, 1)
    | [] => none
  match ts with
  | t :: r => if t.tok == .msym 45 then (plain r).map fun (a, b) => (-a, b) else plain (if t.tok == .msym 43 then r else ts)
  | [] => none

def rangeEndOf (ts : List PTok) : RangeEnd :=
  match figureOf ts with
  | some (a, b) => { num := a, den := b }
  | none =>
    let signs := (withTop 0 ts).zipIdx.filter fun ((t, top), i) => top && i > 0 && (t.tok == .msym 43 || t.tok == .msym 45)
    match signs.getLast? with
    | some ((t, _), i) => match figureOf (ts.drop (i + 1)) with
      | some (a, b) => { term := (ts.take i).map (·.tok), num := if t.tok == .msym 45 then -a else a, den := b }
      | none => { term := ts.map (·.tok) }
    | none => { term := ts.map (·.tok) }

/-- The pieces of a list, `1`, `2` and `3` of `1,2,3`. -/
def listPieces : Nat → List PTok → List (List PTok)
  | 0, ts => [ts]
  | f + 1, ts => match splitTop (· == .msym 44) ts with
    | some (a, _, r) => a :: listPieces f r
    | none => [ts]

/-- What the relation `r` to `e` says of what stands before it: alternatives, each of some conditions; none for a relation that says something else. -/
def sidesBy (r : Tok) (e : List PTok) : Option (List (List RangeSide)) :=
  let endless (ts : List PTok) : Bool := (ts.map (·.tok)).filter (fun t => t != .msym 43 && t != .msym 45) == [.cmd w!"infty"]
  let above (e : List PTok) (strict : Bool) : List RangeSide := if endless e then [] else [.above (rangeEndOf e) strict]
  let below (e : List PTok) (strict : Bool) : List RangeSide := if endless e then [] else [.below (rangeEndOf e) strict]
  -- (`$i=1,\dots,n$`, `$i\in\{1,\dots,n\}$`, `$x\in\{0,1\}$`)
  let values (e : List PTok) : List (List RangeSide) :=
    let ps := listPieces (e.length + 1) e
    if !ps.any isDots then ps.map fun p => [.equal (rangeEndOf p)] else
    [[.integer] ++ ((ps.head?.filter (!isDots ·)).map (above · false)).getD [] ++ ((ps.getLast?.filter (!isDots ·)).map (below · false)).getD []]
  let listedSet (e : List PTok) : Option (List PTok) := match e.head?, e.getLast? with
    | some o, some c =>
      let b := (e.drop 1).dropLast
      if o.tok == .csym 123 && c.tok == .csym 125 && !b.any fun t => [Tok.msym 58, .msym 124, .cmd w!"mid", .cmd w!"colon", .csym 123].contains t.tok then some b else none
    | _, _ => none
  if e.isEmpty then none
  else if r == .msym 60 then some [below e true] else if r == .msym 62 then some [above e true]
  else if isLe r then some [below e false] else if isGe r then some [above e false]
  else if r == .msym 61 then some (values e)
  else if r == .cmd w!"ne" || r == .cmd w!"neq" then some [[.other (rangeEndOf e)]]
  else if r == .cmd w!"in" || r == .cmd w!"notin" then
    let out := r == .cmd w!"notin"
    match intervalOf (formulaOf 0 e), listedSet e with
    | some (o, x, y, c), _ => some (if out then [below x (o != 40), above y (c != 41)] else [above x (o == 40) ++ below y (c == 41)])
    | none, some b =>
      if !out then some (values b) else if (listPieces (b.length + 1) b).any isDots then some [[.outside (e.map (·.tok))]] else
        some [(listPieces (b.length + 1) b).map fun p => .other (rangeEndOf p)]
    | none, none => some [[if out then .outside (e.map (·.tok)) else .inSet (e.map (·.tok))]]
  else none

/-- What a formula says of single letters, `x` of `$0<x<1$` and of `$x\in[0,1]$`; none if it says something else. -/
def sidesSaid (ts : List PTok) : Option (List (List (Codes × RangeSide))) :=
  let turned (r : Tok) : Option Tok :=
    if r == .msym 60 then some (.msym 62) else if r == .msym 62 then some (.msym 60) else if isLe r then some (.cmd w!"ge") else if isGe r then some (.cmd w!"le")
    else if r == .msym 61 || r == .cmd w!"ne" || r == .cmd w!"neq" then some r else none
  let of' (vs : List Codes) (r : Tok) (e : List PTok) : Option (List (List (Codes × RangeSide))) :=
    if (lettersIn [fm 0 e]).any vs.contains then none else
    (sidesBy r e).map fun alts => vs.foldl (fun acc v => acc.flatMap fun a => alts.map fun b => a ++ b.map (v, ·)) [[]]
  let rec go : Nat → List (List (Codes × RangeSide)) → List PTok → Option (List (List (Codes × RangeSide)))
    | 0, _, _ => none
    | f + 1, acc, b => match splitTop isRelTok b with
      | none => some acc
      | some (l, r, rest) =>
        let e := match splitTop isRelTok rest with | some (e, _, _) => e | none => rest
        let left := (singles (formulaOf 0 l)).bind (of' · r.tok e)
        let right := (turned r.tok).bind fun t => (singles (formulaOf 0 e)).bind (of' · t l)
        match left, right with
        | none, none => none
        | l, r => go f (acc.flatMap fun a => (l.getD [[]]).flatMap fun b => (r.getD [[]]).map fun c => a ++ b ++ c) rest
  if isSignature ts || isAlso ts || (relsOf ts).isEmpty then none else (go ((bodyOf ts).length + 1) [[]] (bodyOf ts)).filter (·.length ≤ 16)

/-- What a phrase (`for all $x,y>0$ with $x\ne y$`) says of its letters: alternatives, each of some conditions, and whether it says nothing more, other than what a
noun says. -/
structure PhraseRange where
  alts : List (List (Codes × RangeSide)) := [[]]
  whole : Bool := false

def rangeOf (q : Items) : PhraseRange :=
  let r := q.dropWhile (!·.isM)
  let quiet : List Codes := [w!"for", w!"all", w!"every", w!"each", w!"any", w!"with", w!"such", w!"that", w!"satisfying", w!"where", w!"and", [44]]
  if has [w!"or", w!"not", w!"unless"] q then {} else
  let fs := r.filterMap fun i => match i with | .mt ts => some ts | _ => none
  let said := (fs.filter fun ts => (singles ts).isNone).map sidesSaid
  let alts := said.foldl (fun acc s => acc.flatMap fun a => (s.getD [[]]).map (a ++ ·)) [[]]
  if alts.length > 64 then {} else { alts, whole := !q.isEmpty && said.all (·.isSome) && r.all fun i => i.isM || i.isIn quiet }

/-- Whether two conditions on one letter leave nothing. -/
def RangeSide.denies : RangeSide → RangeSide → Bool
  | .above a s, .below b t | .below b t, .above a s => b.lt a || (b.le a && (s || t))
  | .equal a, .equal b => a.lt b || b.lt a
  | .equal a, .other b | .other b, .equal a => a.le b && b.le a
  | .equal a, .above b s | .above b s, .equal a => a.lt b || (a.le b && s)
  | .equal a, .below b s | .below b s, .equal a => b.lt a || (b.le a && s)
  | .inSet a, .outside b | .outside b, .inSet a => a == b
  | _, _ => false

/-- Whether no object lies in both ranges, `$x>1$` and `$0<x<1$`: where a sentence has one of them in front and the other one behind a later statement, only the second one can be
meant there. Not where the first phrase says more, `for $x>1$ with $f(x)>0$`: this may still hold. -/
def PhraseRange.apart (p q : PhraseRange) : Bool :=
  p.whole && p.alts.all fun a => q.alts.all fun b => a.any fun (v, s) => b.any fun (w, t) => v == w && s.denies t

/-- Whether the second range lies in the first one, for the letters `vs`: `$n\ge2$` in `$n\ge1$`. Then it makes no difference whether the first one holds too. The first one is not
empty: `$i=1$` lies in `$1\le i\le n$`. -/
def PhraseRange.within (vs : List Codes) (p q : PhraseRange) : Bool :=
  let follows (a b : List (Codes × RangeSide)) (v : Codes) (s : RangeSide) : Bool :=
    let through (strict : Bool) (x y : RangeEnd) : Bool := a.any fun (w, s) => match s with
      | .above l sl => x.le l && a.any fun (w', t) => w == w' && (match t with
        | .below u su => u.le y && (!strict || sl || su || x.lt l || u.lt y)
        | _ => false)
      | _ => false
    let le (x y : RangeEnd) : Bool := x.le y || through false x y
    let lt (x y : RangeEnd) : Bool := x.lt y || through true x y
    b.any fun (w, t) => v == w && match s, t with
      | .above x s, .above y t => lt x y || (le x y && (t || !s))
      | .above x s, .equal y => lt x y || (!s && le x y)
      | .below x s, .below y t => lt y x || (le y x && (t || !s))
      | .below x s, .equal y => lt y x || (!s && le y x)
      | .equal x, .equal y | .other x, .other y => x.le y && y.le x
      | .other x, .equal y => lt x y || lt y x
      | .other x, .above y t => lt x y || (le x y && t)
      | .other x, .below y t => lt y x || (le y x && t)
      | .integer, .integer => true
      | .integer, .equal y => y.term.isEmpty && y.den == 1
      | .inSet x, .inSet y | .outside x, .outside y => x == y
      | _, _ => false
  p.whole && q.alts.all fun b => p.alts.any fun a => a.all fun (v, s) => !vs.contains v || follows a b v s ||
    -- (the letters `i`, `n` alone stand for integers)
    (match s with | .integer => Grammar.isIndexNamed v && b.any (fun (w, t) => v == w && !(t matches .inSet _ | .outside _)) | _ => false)

/-- Whether one of the formulas of a phrase puts the letter `v` in an interval, `$x\in[0,1]$`. -/
def inInterval (v : Codes) (q : Items) : Bool := q.any fun i => match i with
  | .mt ts => match splitTop (· == .cmd w!"in") (bodyOf ts) with
    | some (l, _, r) => ((singles (formulaOf 0 l)).getD []).contains v && (intervalOf (formulaOf 0 r)).isSome
    | none => false
  | _ => false

/-- `For every $a>2$ we have $A$, and for every $a>1$ we have $B$`: what stands in front of the first statement says nothing of the second one, and
`Compose.runs` reads the sentence so. Where it has no reading of such a sentence, no other form may put the first phrase in front of the second
statement (`unclearFront`). -/
def reachText : Codes :=
  w!"a later statement of the sentence has a range or a condition of its own, and the words do not say whether what stands in front of the first statement still holds for it: write two sentences, or state all of its conditions there"

/-- The formulas of a phrase that name its objects: `$P$` of `for every path $P$ in $G$ from $u$ to $w$`, `$m$` and `$n$` of `for all integers $m$ and
$n$`, `$x$` and `$y$` of `for all points $x$ in $A$ and $y$ in $B$`. The others describe these objects, or belong to a word (`every $n$-element set $S$`). -/
def objectFormulas (q : Items) : List (List PTok) :=
  let places : List Codes := [w!"in", w!"of", w!"on", w!"from", w!"to", w!"between", w!"through", w!"at", w!"by", w!"over", w!"than", w!"containing",
    w!"joining", w!"connecting"]
  let plural : Bool := (q[1]?).any (·.key == w!"all")
  -- (`ready`: the next formula names an object; `named`: the last one has, and nothing but a comma or `and` stands behind it; `place`: the word before)
  let rec go : (ready named place : Bool) → Items → List (List PTok)
    | _, _, _, [] => []
    | ready, named, place, i :: rest => match i with
      | .mt ts =>
        let size : Bool := (bodyOf ts).any (·.tok == .cmd w!"times") || rest.head?.any (·.isIn [[45]])
        if ready && !size && !place then ts :: go false true false rest else go ready false false rest
      | _ =>
        if i.isIn [w!"every", w!"each", w!"all", w!"any", w!"some", w!"a", w!"an"] then go true false false rest
        else if i.isIn [w!"and", w!"or", [44]] then go (ready || named || (plural && (rest.drop 1).head?.any (·.isIn places))) named false rest
        else go ready false (i.isIn places) rest
  go true false false q

/-- Whether the words of a condition add it to one before it: `if moreover $a<3$`, `if $a<3$ as well`. -/
def addsCondition (h : Items) : Bool :=
  has [w!"moreover", w!"addition", w!"additionally", w!"furthermore", w!"further", w!"also", w!"besides", w!"too"] h ||
    (h.zip (h.drop 1)).any fun (a, b) => a.key == w!"as" && b.key == w!"well"

/-- A condition without `as well` at its end. -/
def withoutAsWell (h : Items) : Items := match h.reverse with
  | b :: a :: rest => if a.key == w!"as" && b.key == w!"well" then dropCommaEnd rest.reverse else h
  | _ => h

/-- What stands in front of the statement `r`: `for every $a>1$`, `if $a>1$`. -/
def ownFront (r : Items) : Items :=
  let ifs : List Codes := [w!"if", w!"whenever", w!"when", w!"unless"]
  if !r.head?.any (·.isIn (w!"for" :: ifs)) then [] else
  let stop (k : Nat) : Bool := (r[k]?).any (·.isIn [w!"we", w!"there", w!"it", w!"one", w!"then"]) || ((r[k]?).any (·.key == [44]) && startsClause (r.drop (k + 1)))
  -- (`if for every $b>1$ we have $f(b)>0$, then …`: up to `then`)
  let whole : Option Nat := if r.head?.any (·.key == w!"for") then none else
    (r.findIdx? (·.key == w!"then")).bind fun k => if has ifs ((r.take k).drop 1) then none else some k
  match whole.orElse fun _ => (List.range r.length).find? fun k => k > 1 && stop k with
  | some k => r.take k
  | none => []

/-- What the words of such a phrase say of the letters that they are about: whether they say what the letter is (a noun, a set), and whether they say more
(`$x>1$`, `with …`). -/
def sayings (q : Items) : List (Codes × Bool × Bool) :=
  let quiet : List Codes := [w!"for", w!"all", w!"every", w!"each", w!"any", w!"some", w!"given", w!"other", w!"if", w!"whenever", w!"when", w!"unless", w!"then",
    w!"or", w!"we", w!"have", w!"also", w!"moreover", w!"in", w!"addition", w!"further", w!"with", w!"such", w!"that", w!"satisfying", w!"where", w!"is", w!"are"]
  let range : Bool := q.head?.any (·.key == w!"for")
  let named : List (List PTok) := if range then objectFormulas (q.takeWhile (!·.isIn [w!"such", w!"with", w!"satisfying", w!"where", w!"which"])) else []
  -- (`if for every $b>1$ we have $f(b)>0$`: a letter of the condition itself)
  let inner : List Codes := if range then [] else phraseLetters (q.drop 1)
  -- (`first`: no formula stands before since the last `and`, so that `if $b$ is a divisor of $a$` is about `b`)
  let rec go : (noun first : Bool) → Items → List (Codes × Bool × Bool)
    | _, _, [] => []
    | noun, first, i :: rest => match i with
      | .mt ts =>
        let sides := splitTop isRelTok (bodyOf ts)
        let placed : Bool := isSignature ts || match sides with
          | some (_, r, _) => [w!"in", w!"subset", w!"subseteq", w!"supset", w!"supseteq"].any (r.tok == .cmd ·)
          | none => false
        let heads := match headLetters ts, sides with
          | [], some (l, _, _) => let ls := lettersIn [fm 0 l]; if ls.isEmpty then letters ts else ls
          | [], none => letters ts
          | ls, _ => ls
        let verb : Bool := rest.head?.any (·.isIn [w!"is", w!"are"])
        let kind : Bool := noun || placed || (verb && (rest.drop 1).head?.any (·.isIn [w!"a", w!"an", w!"integers", w!"real", w!"reals", w!"positive", w!"natural"]))
        let more : Bool := (isStatement ts && !placed) || rest.head?.any (·.isIn [w!"with", w!"such", w!"satisfying", w!"where"]) || (verb && !kind)
        let about : Bool := if range then named.contains ts else first
        (if about then (heads.filter (!inner.contains ·)).map (·, kind, more) else []) ++ go noun false rest
      | _ => go (if i.key == [44] || i.key == w!"and" then noun else !i.isIn quiet) (first || i.isIn [[44], w!"and", w!"or"]) rest
  go false true q

/-- Whether a phrase is one about all objects, `for every $x\in A$`: it introduces its letter anew. -/
def overAll (q : Items) : Bool := q.head?.any (·.key == w!"for") && (q[1]?).any (·.isIn [w!"every", w!"all", w!"each", w!"any"])

/-- Where such words begin behind the statement `r`: a range (`for every $a>1$`, `for $x\in B$`) or a condition (`if $a>1$`), with the words up to the end of
the statement. None for words behind `for` that say nothing of a letter (`a bound for $a$`). -/
def ownTailAt (r : Items) : Option (Items × Nat) :=
  let stated := match cutClause r with | some (a, _, _) => a | none => r
  ((List.range stated.length).find? fun k =>
    let q := stated.drop k
    k > 0 && startsClause (stated.take k) &&
      if q.head?.any (·.key == w!"for") then (sayings q).any fun (_, kind, more) => overAll q || kind || more
      else (ph!"unless" :: conditionWords).any (starts · q) && !iffWords.any (starts · q) &&
        !(stated[k - 1]?).any (·.isIn [w!"only", w!"and", w!"not", w!"exactly", w!"precisely", w!"except", w!"even"])).map (stated, ·)

/-- What stands behind the statement `r`: `for every $a>1$`, `if $a>1$`. -/
def ownTail (r : Items) : Items := match ownTailAt r with
  | some (stated, k) => stated.drop k
  | none => []

/-- Whether the words end behind `, with`, which goes on with the statement before it: `$a$ is decreasing on $(0,1)$, with $a(v)=0$`. -/
def endsInWith (is : Items) : Bool := match cutLast [ph!", with"] is with
  | some (_, _, y) => !has [[44], [59]] y
  | none => false

/-- Over what the statement `r` ranges, in front of it or behind it: `for every $a>1$`, `for $x\in B$`, `if $a>1$` in front. -/
def ownRange (r : Items) : Items :=
  let own := ownFront r
  if !own.isEmpty then own else
  let tail := ownTail r
  if tail.head?.any (·.key == w!"for") then tail else []

/-- A formula without its lower indices, `a>0` of `a_n>0`. -/
def unindexed : Nat → List PTok → List PTok
  | 0, ts => ts
  | _, [] => []
  | f + 1, t :: r => if t.tok != .msym 95 then t :: unindexed f r else match takeGroup r with
    | some (_, r) => unindexed f r
    | none => []

/-- Whether the words name the letter `v` in another place than an index. `$n$ is prime` says of `n` what it is to be, and `$a_n>0$` leaves it to other
words what `n` is. -/
def namesItself (q : Items) (v : Codes) : Bool := q.any fun i => match i with
  | .mt ts => (lettersIn [fm 0 (unindexed (ts.length + 1) (bodyOf ts))]).contains v
  | _ => false

/-- How a condition speaks of its letter: a bound (`$x>1$`), a set (`$x\in A$`), a word (`$n$ is even`), or a noun (`$n$ is an integer`). -/
inductive Saying where
  | bound | set | word | noun
  deriving DecidableEq

/-- What the statements of a phrase or a condition say: the letter that one is about, how it speaks of it, and the letters of the formula. -/
def boundsOf : Items → List (Codes × Saying × List Codes)
  | [] => []
  | .mt ts :: rest =>
    let sides := splitTop isRelTok (bodyOf ts)
    let set : Bool := isSignature ts || match sides with
      | some (_, r, _) => [w!"in", w!"subset", w!"subseteq", w!"supset", w!"supseteq"].any (r.tok == .cmd ·)
      | none => false
    let heads := match headLetters ts, sides with
      | [], some (l, _, _) => let ls := lettersIn [fm 0 l]; if ls.isEmpty then letters ts else ls
      | [], none => letters ts
      | ls, _ => ls
    let here := if isStatement ts then heads.map (·, if set then Saying.set else .bound, letters ts)
      else match rest with
        | i :: j :: _ => if !i.isIn [w!"is", w!"are"] then [] else heads.map (·, if j.isIn [w!"a", w!"an", w!"integers"] then Saying.noun else .word, letters ts)
        | _ => []
    here ++ boundsOf rest
  | _ :: rest => boundsOf rest

/-- Whether the condition `q` can take the place of one of `pre`: two bounds of the same letters (`$x>0$` and `$x<0$`), two sets for one letter, or two
words for one object (`$n$ is even` and `$n$ is odd`). -/
def sameBound (pre q : Items) : Bool :=
  (boundsOf q).any fun (v, how, ls) => (boundsOf pre).any fun (w, how', ls') =>
    v == w && how == how' && (how == .set || (ls.all ls'.contains && ls'.all ls.contains))

/-- `If $x>0$, then $A$, and if $x<0$, then $B$` where nothing has introduced `x`. -/
def firstIfText (v : Codes) : Codes :=
  w!"the first `If` binds $" ++ v ++ w!"$ with its condition, and a later `if` of the sentence is about $" ++ v ++
    w!"$ too: it would be read under the first condition. Bind $" ++ v ++ w!"$ before (Let $" ++ v ++ w!"$ be …), or write two sentences"

/-- The finding about a sentence where a phrase or a condition in front of a later statement is about a letter of which what stands in front of the first
one speaks, `$a$` of `If $a>2$, then $A$, and for every $a>1$ we have $B$` and of `If $a>2$, then $A$, and $B$ for every $a>1$`. Not where the first one says what the letter is and no more, and the later one is a
bound alone: one more condition (`For every prime $p$ we have $A$, and for $p>2$ we have $B$`), nor where the words add the condition to the first one (`and if
moreover $a<3$`). A semicolon, and `, while if`, begin another sentence. `avoid`: the letters in force; `read`: whether `Compose.read` reads the sentence.

* The first condition introduces the letter (`If $a>2$, …` without an `a` in force): the later one cannot be read, since `a` has no words of its own that
  say what it is.
* It is a condition on a letter in force: `Compose.read` says what the later one means, and no other form may.
* A phrase introduces it (`For every $a>2$ …`): so for a later phrase, and a later `if $a>3$` is one more condition. With a letter in force the older
  forms read this: `for every $x\in B$` and, behind a bound alone, `for $x>1$` introduce another `x`, and `for $x>1$` behind a set or a noun alone is one
  more condition; the others they get wrong.
* A range behind a later statement (`…, and $B$ for every $a>1$`) introduces the letter anew: a finding where the first condition does so too. A condition or a bound there (`…, and $B$ if $a<0$`) may take
  the place of the first one if it is of the same kind (`sameBound`), and is one more condition otherwise. -/
def unclearFront (avoid : List Codes) (read : Bool) (toks : List PTok) : Option Unclear := do
  let is := items (sentenceBody toks)
  let is := (after assumptionWords is).getD is
  let rec split : Items → Items → List Items
    | cur, [] => [cur]
    | cur, i :: rest =>
      if i.key == [59] then cur :: split [] rest
      else if i.isIn [w!"while", w!"but", w!"whereas"] && rest.head?.any (·.key == w!"if") then cur :: split [] rest
      else split (cur ++ [i]) rest
  (split [] is).findSome? fun p => do
    let p := withoutOpenings 4 p
    let pre := ownFront p
    let said := sayings pre
    if said.isEmpty then none
    let ifs (q : Items) : Bool := !q.head?.any (·.key == w!"for")
    -- (`For every $x\in A$`, `For every $x>1$ with $x\in A$`: a set for the letter)
    let inSet (v : Codes) : Bool := (boundsOf pre).any fun (w, how, _) => v == w && how == .set
    let b := p.drop pre.length
    (List.range b.length).findSome? fun i => do
      if i == 0 || !(b[i - 1]?).any (·.isIn [[44], w!"and", w!"so", w!"hence", w!"thus", w!"therefore", w!"but", w!"while", w!"whereas", w!"moreover"]) then none
      let r := b.drop i
      -- (`$A$, if and only if $x>1$`: no condition of its own)
      if (iffWords ++ [ph!"only if", ph!"only when"]).any (starts · r) then none
      let own := ownFront r
      let behind := own.isEmpty
      let own := if behind then ownTail r else own
      if own.isEmpty || addsCondition own then none
      -- (`For $0<v<1$ we have …, with $a(v)=0$ for $v\ge\frac12$ and $b(v)=1$ for $v\le\frac12$`: what stands behind `, with` belongs to the statement
      -- before it, and has its range too)
      if behind && !overAll own && endsInWith (b.take (i + ((ownTailAt r).map (·.2)).getD 0)) then none
      let (v, _) ← (sayings own).find? fun (v, kind, more) => said.any fun (w, kind', more') => v == w &&
        let adds : Bool := kind' && !more' && !kind && more
        let known : Bool := avoid.contains v
        -- (whether a phrase in front introduces the letter, or a condition is about it)
        if if known then overAll pre else !ifs pre then
          if !behind then
            if !known then !adds && !read && !ifs own else
            !read && (if ifs own then !kind' else if kind then !overAll own && (more' || inSet v) else kind' && more')
          else if overAll own then !read
          else if ifs own then known && !kind'
          else if known then !kind' || sameBound pre own else !read && (!adds || (rangeOf pre).apart (rangeOf own))
        else if !behind then !adds && (!known || !read)
        else if overAll own then (if known then !read else namesItself pre v)
        else if ifs own || known then sameBound pre own
        else namesItself pre v
      let msg := if ifs pre && !behind && ifs own && !avoid.contains v then firstIfText v else reachText
      let first := p.take (pre.length + i)
      let first := (first.reverse.dropWhile fun x => !(x.isM || (match x with | .wd .. => true | _ => false)) || x.isIn [w!"and", w!"so", w!"hence", w!"thus", w!"therefore",
        w!"but", w!"while", w!"whereas", w!"moreover"]).reverse
      -- (`If $n>0$, then $n$ and $n+2$ are positive if $n>5$`: one statement)
      let stated := dropComma (first.drop pre.length)
      if !startsClause (dropComma ((after [ph!"then"] stated).getD stated)) then none
      some ⟨msg, [first, r].map fun is => flat is ++ [period (posOf is)]⟩

/-- The words with which a statement begins behind the comma of a condition or a range. -/
def claimOpenings : List (List Codes) := [ph!"we have", ph!"we get", ph!"we obtain", ph!"one has", ph!"it holds", ph!"it follows", ph!"there is", ph!"there are", ph!"there exists",
  ph!"there exist"]

/-- The words of a sentence with `then` behind its first condition, where only `we have` or the like stands there: `If $A$, we have $B$`. -/
def withThen (is : Items) : Items :=
  match (List.range is.length).find? fun i => (is[i]?).any (·.key == [44]) && (ph!"then" :: claimOpenings).any (starts · (is.drop (i + 1))) with
  | some i => if has [w!"if"] (is.take i) && claimOpenings.any (starts · (is.drop (i + 1))) then
      is.take (i + 1) ++ say (posOf (is.drop (i + 1))) ph!"then" ++ is.drop (i + 1) else is
  | none => is

/-- Whether a condition stands in front of the sentence, `If $A$, …`, `For every integer $n$, if $A$, …`. -/
def condInFront (toks : List PTok) : Bool :=
  let is := withoutOpenings 4 (items (sentenceBody toks))
  let is := match after [ph!"then"] is with | some r => dropComma r | none => is
  is.head?.any (·.key == w!"if") || (is.head?.any (·.key == w!"for") && (List.range is.length).any fun i =>
    (is[i]?).any (·.key == [44]) && (is[i + 1]?).any (·.key == w!"if") && !has [w!"if", w!"then"] (is.take i))

/-- Whether a later statement has an `if` of its own in front of it, as the first one has: `For every integer $n$, if $A$, then $B_1$ and $B_2$, and if $C$, then $D$`. The condition `A` is
one of `B_1` and of `B_2` there, and none of `D`. -/
def ifsInFront (toks : List PTok) : Bool :=
  let is := withThen (items (sentenceBody toks))
  let (pre, b) := front 4 (withoutOpenings 4 is)
  has [w!"if"] pre && (List.range b.length).any fun i =>
    let r := b.drop i
    let own := ownFront r
    i > 0 && r.head?.any (·.key == w!"if") && !iffWords.any (starts · r) && !own.isEmpty && !addsCondition own &&
      ((b[i - 1]?).any (·.isIn [w!"and", w!"but", w!"while", w!"whereas", w!"moreover", w!"furthermore"]) ||
        ((b[i - 1]?).any (·.key == [44]) && (r[own.length]?).any (·.key == w!"then")))

/-- Whether the sentence ends with `, that is,` and a statement that introduces the letters of its first range itself: `For fixed $u<1$, the function is small, and
for fixed $u>1$ it is large, that is, for every $u\in A$, we have $B$.` -/
def restatesRange (toks : List PTok) : Bool := match cutLast [ph!", that is ,"] (items (sentenceBody toks)) with
  | some (a, _, r) =>
    let own := quantified (ownFront r)
    let first := sayings (ownFront (withoutOpenings 4 a))
    !first.isEmpty && first.all fun (v, _, _) => own.contains v
  | none => false

/-- A symbol applied to arguments, `h_k` and `0` of `$h_k(0)$`. -/
def applied (ts : List PTok) : Option (List PTok × List PTok) := do
  let deep (o c : Tok) (us : List PTok) : Int := (us.countP (·.tok == o) : Int) - us.countP (·.tok == c)
  let i ← (List.range ts.length).find? fun i => (ts[i]?).any (·.tok == .msym 40) && deep .lbrace .rbrace (ts.take i) == 0
  let args := (ts.drop (i + 1)).dropLast
  if !(ts.getLast?).any (·.tok == .msym 41) || (defHead (ts.take i)).isNone then none
  -- (not `f(0)+f(1)`)
  if (List.range (args.length + 1)).any (fun j => deep (.msym 40) (.msym 41) (args.take j) < 0) then none
  some (ts.take i, args)

/-- Whether the pieces of a sentence are nothing but definitions, their ranges and values: formulas, and between them the words that join them, or those of a range (`ranged`), `for every
nonzero real number $x$`. -/
def onlyDefines : Bool → Items → Bool
  | _, [] => true
  | ranged, x :: r =>
    if x.isM then onlyDefines false r
    else if x.isIn [w!"for", w!"if", w!"when", w!"whenever", w!"where", w!"with"] then onlyDefines true r
    else (ranged || x.isIn [[44], [59], w!"and", w!"let", w!"set", w!"put", w!"define", w!"write", w!"we", w!"while", w!"whereas", w!"but", w!"also", w!"further", w!"furthermore",
      w!"moreover", w!"in", w!"addition"]) && onlyDefines ranged r

/-- A function that a sentence defines by a formula, and a value of it that the sentence gives by an equation of its own, `$f(x)$` with `$x$`, and `$f(0)$` with `$0$`: `We put
$f(x)=\frac{\sin x}x$, and $f(0)=1$.` The words do not say whether the value is a part of the definition or a claim about it. Where they give the range of the formula and the
value lies outside of it, `For $x\ne0$ we put …`, it is a part (`Grammar.pointDefsOf`). -/
def valueBeside (is : Items) : Option ((List PTok × List PTok) × (List PTok × List PTok)) := do
  let is := is.dropWhile (!·.isIn [w!"let", w!"set", w!"put", w!"define", w!"write"])
  if !onlyDefines false is then none
  let equations := is.filterMap fun i => match i with
    | .mt ts => (do
      let (l, e, d) ← splitTop isRelTok (bodyOf ts)
      if e.tok != .msym 61 && e.tok != .cmd w!"coloneqq" then none
      let (h, as) ← applied l
      some (l, h.map (·.tok), as, d.map (·.tok)) : Option (List PTok × List Tok × List PTok × List Tok))
    | _ => none
  equations.findSome? fun (l, h, as, d) => do
    let vs ← lettersOf as
    -- (a recursion, `$f(n)=2f(n-1)$`)
    if vs.eraseDups.length != vs.length || (List.range d.length).any (fun i => (h ++ [Tok.msym 40]).isPrefixOf (d.drop i)) then none
    let (l', _, as', _) ← equations.find? fun (_, h', as', _) => h' == h && as'.map (·.tok) != as.map (·.tok)
    some ((l, as), (l', as'))

/-- `A, and hence B`: both statements, each behind the front. Not if `B` speaks of an object that `A`
introduces (`there is a root $r$ of $f$, and hence $f(r)=0$`). A binder at the end of one of them opens
both, if both name what it binds (`$0a=0$ for all $a\in R$, and moreover $(-1)a=-a$`). A condition at the
end is one of `B` alone after a plain `and` or a semicolon (`$x^2\ge0$, and $x^2>0$ if $x\ne0$`): after `and
hence` it may be meant for both, and there is no step. -/
def consequenceStep (c : Ctx) (pre b : Items) : Step := (do
  let (a, link, r) ← cutClause b
  -- (`We put $f(x)=\frac{\sin x}x$, and $f(0)=1$.`: a definition and no claim)
  if r.head?.any (·.key == w!"if") || (valueBeside (pre ++ b)).isSome then none
  -- (`A and hence B, or C`: `A` and `B` are the first alternative)
  if (cut [ph!", or"] r).isSome || (!link.head?.any [[44], [59]].contains && has [w!"or"] r) then none
  let commaEnd (x : Items) : Bool := (x.getLast?).any (·.key == [44])
  let conditional (r : Items) : Bool := match cut [ph!"if", ph!"when", ph!"whenever", ph!"provided", ph!"unless", ph!"as long as", ph!"assuming", ph!"once"] r with
    | some (x, _, _) => commaEnd x || ![ph!", and", ph!";", ph!", while", ph!", whereas", ph!", but"].contains link
    | none => false
  -- (`A, and B, if and only if C`: the equivalence is about both; `A and hence B if and only if C if D`)
  if (match cut iffWords r with | some (x, _, y) => commaEnd x || conditional x || conditional y | none => conditional r) then none
  -- (`A if B, and C`: `C` may be a part of the condition; `A if and only if B, so C`: `C` follows from the equivalence)
  let unclear : Bool := match cut iffWords a with
    | some (x, _, y) => if [ph!", so", ph!", hence", ph!", thus", ph!", therefore", ph!"; hence", ph!"; thus", ph!"; therefore"].contains link then has sideLinks (x ++ y) else true
    | none => has sideLinks a
  -- (`For every $a>2$ we have $A$; for every $a>1$ we have $B$`, `…; $B$ for every $a>1$`: a sentence of its own, as behind `; if`)
  let said := sayings pre
  if link.head? == some [59] && (sayings (ownRange r)).any fun (v, _) => said.any (·.1 == v) then some [pre ++ a, r] else
  -- (`If $a>2$, then $A$; $B$ if $a<0$`; behind `For every integer $a>2$`, which says what `a` is, one more condition)
  if link.head? == some [59] && sameBound pre (ownTail r) && !pre.head?.any (·.key == w!"for") then some [pre ++ a, r] else
  eachBehind c pre a r unclear false : Option (List Items)).toList

/-- What the words of a statement up to its verb say of the objects that it speaks about: something of each of them (`every integer $n$ satisfies …`),
that there is one (`some integer $n$ satisfies …`, `there is an integer $n$ with …`), that there is none, or how many there are (`no integer $n$
satisfies …`, `not every …`, `at most one …`), or nothing of the kind (`$x$ is positive`). -/
inductive SubjectKind where
  | each | some | count | plain
  deriving DecidableEq

def subjectKind (is : Items) : SubjectKind :=
  let counts : List Codes := [w!"no", w!"none", w!"neither", w!"not", w!"exactly", w!"precisely", w!"most", w!"least", w!"many", w!"finitely", w!"infinitely", w!"few", w!"only"]
  let rec go : Codes → Items → SubjectKind
    | _, [] => .plain
    | last, i :: rest =>
      if i.isIn counts then .count
      -- (`the set of all $x\in A$ is finite`: no range)
      else if i.isIn [w!"every", w!"each", w!"any"] || (i.key == w!"all" && last != w!"of") then .each
      else if i.key == w!"some" then .some
      else if i.isIn verbWords then .plain else go i.key rest
  if is.head?.any (·.key == w!"there") then
    (match go [] (is.drop 1 |>.dropWhile (·.isIn [w!"is", w!"are", w!"exists", w!"exist", w!"does", w!"do"]) |>.take 1) with | .count => .count | _ => .some)
  else go [] is

/-- The letters that stand for the first time where the words of a sentence introduce them, `$x$` in `a real number $x$` and `every $x\in A$`,
`$a$` and `$b$` in `two integers $a$ and $b$` and `fix real numbers $a$, $b$`, and the unknown of `the equation $x^2=2$`: a word for one object or for all of
them, or a word like `fix`, and a noun right before the letter (`isNoun`). -/
def announced (isNoun : Codes → Bool) (is : Items) : List Codes :=
  let one : List Codes := [w!"a", w!"an", w!"some", w!"any", w!"every", w!"each", w!"no", w!"all", w!"two", w!"three", w!"four", w!"given"]
  let verbs : List Codes := [w!"fix", w!"consider", w!"take", w!"choose", w!"pick"]
  let ends : List Codes := [w!"of", w!"in", w!"on", w!"with", w!"such", w!"that", w!"is", w!"are", w!"be", w!"has", w!"have", w!"if", w!"then", w!"for", w!"to",
    w!"by", w!"from", w!"than", w!"between", w!"where", w!"which", w!"satisfying", w!"satisfies", w!"satisfy", w!"containing", w!"not", w!"as"]
  -- `phrase`: a word for one object or for all, or a verb, stands before; `ready`: the next formula is that of the phrase; `listed`: a letter of the
  -- phrase stands before (`$x$, $y$ and $z$`); `solved`: the next formula is an equation or a polynomial
  let rec go : Items → (phrase ready listed solved : Bool) → (seen found : List Codes) → List Codes
    | [], _, _, _, _, _, found => found
    | .wd w _ :: r, phrase, _, listed, _, seen, found =>
      if listed && w == w!"and" then go r false true true false seen found else
      if one.contains w then go r true true false false seen found else
      if verbs.contains w then go r true false false false seen found else
      if [w!"equation", w!"polynomial"].contains w then go r false false false true seen found else
      if ends.contains w then go r false false false false seen found else
      go r phrase (phrase && isNoun w) false false seen found
    | .ot t :: r, _, _, listed, _, seen, found => if listed && t.tok == .punct 44 then go r false true true false seen found else go r false false false false seen found
    | .mt ts :: r, _, ready, listed, solved, seen, found =>
      let new : List Codes :=
        if solved then (match letters ts with | [v] => [v] | _ => []) else
        if !ready then [] else if listed then (singles ts).getD [] else introduces { avoid := [] } ts
      let found := found ++ new.filter (!seen.contains ·)
      go r false false (!solved && !new.isEmpty) false (seen ++ (letters ts).filter (!found.contains ·)) found
  go is false false false false [] []

/-- Whether a statement after `for every …` goes on after `and` with one that names none of the letters of the phrase and has no
quantifier of its own (`for every $x\in A$ we have $x<0$ and $n>3$`): the words do not show whether the phrase is about it too. -/
def unclearScope (c : Ctx) (is : Items) : Bool :=
  match after [ph!"for every", ph!"for all", ph!"for each", ph!"for any"] is with
  | none => false
  | some r =>
    let k := (r.findIdx? (·.isIn [[44], w!"we", w!"there", w!"it"])).getD r.length
    let ls := newLetters c (r.take k)
    let rec go : Nat → Items → Bool
      | 0, _ => false
      | f + 1, r => match cut [ph!"and"] r with
        | some (_, _, q) =>
          let here := match cut [ph!"and"] q with | some (x, _, _) => x | none => q
          (startsClause here && !here.head?.any (·.isIn [w!"for", w!"every", w!"each", w!"there", w!"no", w!"all"]) &&
            !(lettersIn here).any ls.contains) || go f q
        | none => false
    go 8 (r.drop k)

/-- `A if and only if B`: the same with its sides exchanged, or its two directions. Not with a binder
in one side for a letter of the other one. -/
def iffStep (c : Ctx) (pre b : Items) : Step :=
  match cut iffWords b with
  | some (p, _, q) =>
    let p := (after [ph!"we have that", ph!"we have"] p).getD p
    let q := (after [ph!"we have that", ph!"we have"] q).getD q
    -- (`A and B if and only if C`: of `B` alone or of both, `unclearEquivalence`; `A and B hold if and only if C`: of both)
    let (p, clear) : Items × Bool := match jointStatements p with
      | some ss => ((ss.intersperse (say (posOf p) ph!"and")).flatten, true)
      | none => (p, !joinedByAnd p)
    let known := c.avoid ++ lettersIn pre
    -- (`A if and only if B, so C`: the last statement is no part of the second side)
    if !clear || !startsClause p || !startsClause q || (cut iffWords q).isSome || (cutClause q).isSome || has [w!"if", w!"then", w!"or", w!"any", [59]] (p ++ q) ||
        ((lettersIn p).filter (!known.contains ·)).any (lettersIn q).contains || has [[44]] p || unclearScope c p || unclearScope c q then [] else
    let pos := posOf q
    let words (is : Items) : Bool := is.any fun i => !i.isM
    -- (a phrase at the start of a side would be about both sides if that side came first: `A if and only if for every $x$, B`)
    let opens (is : Items) : Bool := is.head?.any (·.isIn [w!"for", w!"given", w!"whenever", w!"when", w!"with", w!"under", w!"in", w!"on", w!"if"])
    (if !words p && words q && !opens q && !(afterJoins q).any startsClause then [[pre ++ q ++ say pos ph!"if and only if" ++ p]] else []) ++
    (match addCond pre (p.map tidy), addCond pre (q.map tidy) with
      | some a, some b => [[a ++ q, b ++ p.map tidy]]
      | _, _ => [])
  | none => []

/-- A plural noun phrase in the singular, with its article (`integers`, `real numbers`). -/
def singularNP (is : Items) : Option Items := do
  let head := is.takeWhile fun i => match i with | .wd w _ => ![w!"of", w!"in", w!"on", w!"with", w!"such", w!"over", w!"from", w!"to", w!"satisfying"].contains w | .ot p => p.tok == .punct 45 | _ => false
  let l ← head.getLast?
  let (n, t) ← match l with | .wd w t => some (w, t) | _ => none
  let s ← Grammar.DefForm.singular n
  let h ← head.head?
  let first := if head.length == 1 then s else h.key
  let art : Codes := match first with | x :: _ => if [97, 101, 105, 111, 117].contains x && !(first.take 3 == w!"uni") then w!"an" else w!"a" | [] => w!"a"
  some (say (posOf is) [art] ++ head.dropLast ++ [.wd s (W t.pos s)] ++ is.drop head.length)

/-- Whether the words after `are` are an adjective of each subject. (`coprime` is one of both.) -/
def eachAdjective (p : Items) : Bool := match p with
  | .wd w _ :: _ => !(p.any fun i => i.isIn [w!"coprime", w!"relatively", w!"disjoint", w!"distinct", w!"equal", w!"equivalent", w!"independent",
      w!"orthogonal", w!"isomorphic", w!"homeomorphic", w!"homotopic", w!"parallel", w!"adjacent", w!"congruent", w!"proportional", w!"different",
      w!"comparable", w!"conjugate", w!"similar", w!"perpendicular", w!"commensurable", w!"mutually", w!"pairwise", w!"jointly", w!"inverse",
      w!"inverses", w!"consecutive", w!"twin", w!"complementary", w!"linearly", w!"same", w!"not", w!"either", w!"neither", w!"or", w!"both", w!"together"]) &&
      ![w!"the", w!"a", w!"an", w!"all", w!"in"].contains w
  | _ => false

/-- `If $x$ is positive, then $x^2$ is too`, `$2$ is positive, and $3$ is as well`: with `so is $x^2$`, `so is $3$`. -/
def tooStep (pre b : Items) : Step :=
  let turned (r : Items) : Option Items := do
    let (t, v, q) ← cut [ph!"is", ph!"are"] r
    -- (`is as well` has lost its last words here, which add nothing elsewhere)
    if t.isEmpty || !(q.isEmpty || (after [ph!", too", ph!"too", ph!"as well"] q).any (·.isEmpty)) then none
    some (say (posOf r) (w!"so" :: v) ++ t)
  match turned b, cut [ph!", and", ph!"and"] b with
  | some r, _ => if pre.isEmpty then [] else [[pre ++ r]]
  | none, some (a, w, r) => ((turned r).map fun r => [pre ++ a ++ say (posOf r) w ++ r]).toList
  | none, none => []

/-- `S is P, and so is T`, `If S is P, then so is T`: `T is P`. -/
def soIsStep (pre b : Items) : Step :=
  -- the predicate of the one clause before
  let predicate (a : Items) : Option (Bool × Items) := do
    let (s, v, p) ← cut [ph!"is", ph!"are"] a
    if s.isEmpty || p.isEmpty || has verbWords p || has verbWords s || has [w!"and", w!"or", w!"not"] p then none
    some (v == ph!"are", p)
  let build (are : Bool) (p : Items) (r : Items) : Option Items := do
    let (are', t) ← match r with
      | .wd v _ :: t => if v == w!"is" then some (false, t) else if v == w!"are" then some (true, t) else none
      | _ => none
    let (t, more) := match cut [ph!"for", ph!"if", ph!"when", ph!"whenever", [[44]], ph!"and hence"] t with
      | some (x, w, y) => (x, say (posOf t) w ++ y)
      | none => (t, [])
    if t.isEmpty || has verbWords t then none
    let p ← if are == are' then some p
      else if are then (if eachAdjective p && (singularNP p).isNone then some p else singularNP p)
      else if eachAdjective p then some p else none
    some (t ++ say (posOf r) [if are' then w!"are" else w!"is"] ++ p ++ more)
  match after [ph!"so"] b with
  | some r => (do
      let (_, _, c) ← cutLast [ph!"if"] pre
      let (are, p) ← predicate (dropCommaEnd c.dropLast)
      let out ← build are p r
      some [pre ++ out] : Option (List Items)).toList
  | none => (do
      let (a, _, r) ← cut [ph!", and so", ph!"and so", ph!"if and only if so"] b
      if !r.head?.any (·.isIn [w!"is", w!"are"]) then none
      -- (`We have that $S$ is $P$, and so is $T$`)
      let (are, p) ← predicate (frontAndStatement a).2
      let out ← build are p r
      let link := if (cut [ph!"if and only if so"] b).isSome then ph!"if and only if" else ph!"and"
      some [pre ++ a ++ say (posOf r) link ++ out] : Option (List Items)).toList

/-- `If $S$ converges, then so does $T$`, `$S$ has a zero, and so does $T$`: `$T$ converges`, `$T$ has a zero`. Not where the words after the verb
name an object of the subject before it (`If $x$ divides $x^2$, then so does $y$`). -/
def soDoesStep (pre b : Items) : Step :=
  -- the verb of the one clause before, and what follows it
  let predicate (a : Items) : Option ((Codes × Codes) × Items) := do
    let i ← a.findIdx? fun x => verbForms.any fun f => x.key == f.1 || x.key == f.2
    let v ← a[i]?
    let f ← verbForms.find? fun f => v.key == f.1 || v.key == f.2
    let s := a.take i
    let p := a.drop (i + 1)
    let links : List Codes := [w!"and", w!"or", w!"not", w!"if", w!"but", w!"for", w!"when", w!"whenever", w!"that", w!"which", w!"such", w!"where", [44], [59]]
    -- (not the verb of `we have`)
    if s.isEmpty || s.getLast?.any (·.isIn [w!"we", w!"one", w!"i"]) || has verbWords s || has (verbWords ++ links) p || (lettersIn p).any (lettersIn s).contains then none
    some (f, p)
  let build (f : Codes × Codes) (p r : Items) : Option Items := do
    let .wd v _ :: t := r | none
    let form ← if v == w!"does" then some f.1 else if v == w!"do" then some f.2 else none
    let (t, more) := match cut [ph!"for", ph!"if", ph!"when", ph!"whenever", [[44]], ph!"and hence"] t with
      | some (x, w, y) => (x, say (posOf t) w ++ y)
      | none => (t, [])
    if t.isEmpty || has verbWords t then none
    some (t ++ say (posOf r) [form] ++ p ++ more)
  match after [ph!"so"] b with
  | some r => (do
      let (_, _, c) ← cutLast [ph!"if"] pre
      let (f, p) ← predicate (dropCommaEnd c.dropLast)
      some [pre ++ (← build f p r)] : Option (List Items)).toList
  | none => (do
      let (a, w, r) ← cut [ph!", and so", ph!"and so", ph!"if and only if so"] b
      -- (`We have $f$ vanishes at $0$ if and only if so does $2f$`)
      let (f, p) ← predicate (frontAndStatement a).2
      some [pre ++ a ++ say (posOf r) (if w == ph!"if and only if so" then ph!"if and only if" else ph!"and") ++ (← build f p r)] : Option (List Items)).toList

/-- `it` and `its` after the only formula before them: the object is named again. With two formulas
before it, a pronoun may mean either: there is no step. -/
def pronounStep (is : Items) : Step :=
  let i := is.findIdx fun x => x.isIn [w!"it", w!"its"]
  let before := is.take i
  -- (a numeral is no object that a pronoun means: `$n$ is divisible by $4$ …, it`)
  let object (x : Item) : Bool := match x with
    | .mt ts => (bodyOf ts).any fun t => match t.tok with | .mnum _ => false | _ => true
    | _ => false
  let named := before.filterMap fun x => match x with | .mt ts => if object x then some ts else none | _ => none
  -- (another object before the pronoun: `the center of $G$`, `$G$ has a center`)
  let j := before.findIdx object
  let after' := before.drop (j + 1)
  let other : Bool := (j ≥ 1 && (before[j - 1]?).any (·.isIn [w!"of", w!"in", w!"on", w!"at", w!"over", w!"from", w!"to", w!"with", w!"by", w!"between"])) ||
    (List.range after'.length).any fun k => (after'[k]?).any (·.isIn [w!"a", w!"an", w!"the", w!"one", w!"some", w!"every", w!"each", w!"no", w!"its", w!"two", w!"any", w!"all"]) &&
      !(k ≥ 1 && (after'[k - 1]?).any (·.isIn [w!"is", w!"be"]))
  match is[i]?, named with
  | some p, [ts] =>
    -- (`$f$ attains its maximum`: a form of its own)
    if isStatement ts || other || (p.key == w!"its" && before.getLast?.any (·.key == w!"attains")) then [] else
    let obj : Item := match mapName ts with | some f => fm p.pos f | none => .mt ts
    let r := is.drop (i + 1)
    if p.key == w!"it" then
      (if r.head?.any (·.isIn verbWords) && !starts ph!"is true" r && !starts ph!"holds" r && !starts ph!"is not true" r then [[before ++ [obj] ++ r]] else [])
    else
      let noun := r.takeWhile fun x => match x with
        | .wd w _ => !verbWords.contains w && !goesOn.contains w && w != w!"if"
        | .ot t => t.tok == .punct 45
        | _ => false
      if noun.isEmpty then [] else [[before ++ say p.pos ph!"the" ++ noun ++ say p.pos ph!"of" ++ [obj] ++ r.drop noun.length]]
  | _, _ => []

def quantifiers : List Codes := [w!"all", w!"every", w!"each", w!"any"]

/-- The formulas behind the word `w` and before one of the words `ends`, `$x>0$` and `$y>0$` of `$f(x)>y$ for all $x>0$ and $y>0$`: the place of each among the words, which are counted
from `n` on, and the letters that it introduces. `inside`: whether the words stand behind `w`. -/
def introducedAt (w : Codes) (ends : List Codes) : Bool → Nat → Items → List (Nat × List Codes)
  | _, _, [] => []
  | inside, n, .mt ts :: r => (if inside then [(n, introduces { avoid := [] } ts)] else []) ++ introducedAt w ends inside (n + 1) r
  | inside, n, i :: r => introducedAt w ends (i.isIn [w] || (inside && !i.isIn ends)) (n + 1) r

/-- The formulas of the ranges, `for …`, and of the objects behind `there is` (`introducedAt`). -/
def rangesAt (is : Items) : List (Nat × List Codes) :=
  introducedAt w!"for" [w!"if", w!"iff", w!"whenever", w!"when", w!"provided", w!"unless", w!"then", w!"we", w!"there", w!"such", w!"that", w!"where", w!"is", w!"are", w!"has",
    w!"have", [59]] false 0 is
def objectsAt (is : Items) : List (Nat × List Codes) :=
  introducedAt w!"there" [w!"with", w!"such", w!"that", w!"satisfying", w!"so", w!"for", w!"if", w!"then", w!"we", [44], [59]] false 0 is

/-- The letters of the ranges behind the statement of a sentence, `$f(x)\ge0$ for all $x\in[0,1]$`, `… for $x>0$ and $y>0$`: they are those of this
statement alone. A range in front of the statement, also after `we have` (`We have for all $x\in[0,1]$ …`), holds for the later sentences too. -/
def lettersBehind (is : Items) : List Codes :=
  let rec skip : Nat → Items → Items
    | 0, is => is
    | f + 1, is => match (after [ph!"then", ph!"we have", ph!"it holds", ph!"there holds", ph!"one has"] is).map dropComma <|> afterOpening is with
      | some r => skip f r
      | none => is
  let b := skip 4 (front 4 (skip 4 is)).2
  if b.head?.any (·.isIn [w!"for", w!"every", w!"each", w!"all", w!"any", w!"no"]) then [] else (rangesAt b).flatMap (·.2)

/-- A statement that says which object it is about, `$x$ is [not] the integer with $2x=4$`: what stands in front of `is`, and the words behind `the`. -/
def isThe (is : Items) : Option (Items × Items) := do
  let k ← is.findIdx? (·.isIn [w!"is", w!"are", w!"be"])
  let r := is.drop (k + 1)
  let r := if r.head?.any (·.key == w!"not") then r.drop 1 else r
  if k == 0 || !r.head?.any (·.key == w!"the") then none
  some (is.take k, r.drop 1)

/-- Whether a condition among the words with which a statement says which object it is about names one of the letters `vs`, and the object does not: `$e$ is
the element of $G$ with $ex=x$` for `x`. A range of `x` behind it belongs to the condition (`Grammar.everyNPAfter`). -/
def describes (vs : List Codes) (is : Items) : Bool := match isThe is with
  | some (s, np) => !(lettersIn s).any vs.contains && (lettersIn (np.dropWhile fun i =>
      !i.isIn [w!"with", w!"such", w!"satisfying", w!"satisfies", w!"that", w!"which", w!"whose", w!"where"])).any vs.contains
  | none => false

/-- `for $x\in G$` as `for all $x\in G$`. -/
def withAll (range : Items) : Items := match range with
  | f :: x :: r => if f.key == w!"for" && x.isM then say (posOf range) ph!"for all" ++ x :: r else range
  | _ => range

/-- The sides of the relations of a formula, `0`, `x` and `1` of `0<x<1`. -/
def sidesOf (ts : List PTok) : List (List PTok) :=
  let rec go : Nat → List PTok → List (List PTok)
    | 0, _ => []
    | f + 1, b => match splitTop isRelTok b with
      | some (l, _, r) => l :: go f r
      | none => [b]
  let b := bodyOf ts
  go (b.length + 1) b

/-- Whether the formula `ts` is a bound on a letter alone for which `own` holds, `$p>2$`, `$a<b$`, `$x\in A$`: a condition on it; not `$m^2\ge m$`, which has the letter on both sides. -/
def boundOnOne (own : Codes → Bool) (ts : List PTok) : Bool :=
  let alone (side : List PTok) : Bool := match letterAt (side.filter (·.tok != .msym 124)) with
    | some (v, []) => own v && ((sidesOf ts).filter fun s => (letters (formulaOf 0 s)).contains v).length ≤ 1
    | _ => false
  (sidesOf ts).any alone && ((letters ts).all own || relsOf ts == [.cmd w!"in"])

/-- The finding about a statement behind a clause with `where` whose sentence has a condition behind its statement, `$x<c$ if $x\le0$, where $c=1$, and $x\le|x|$`: it may be one more
condition, or be said beside the others. Not about what goes on with the clause: a bound on a letter that the clause introduces with a noun (`where $c$ is a real number, and $c>0$`), and
another letter (`where $a=1$, $b=2$, and $c=3$`). `a`: the words in front of the clause, `r`: those behind its `where`. -/
def whereBehindCondition (known : List Codes) (a r : Items) : Option Unclear := do
  if has [w!"suppose", w!"assume"] (a.takeWhile (!·.isM)) then none
  let main := (a.reverse.takeWhile (!·.isIn [w!"then"])).reverse
  let conditions : List Codes := [w!"if", w!"when", w!"whenever", w!"provided", w!"assuming", w!"unless", w!"once", w!"long", w!"given", w!"case"]
  let k ← (List.range main.length).find? fun k => (main.take k).any (·.isM) && (main[k]?).any (·.isIn conditions) && !(main[k + 1]?).any (·.isIn [w!"and"]) &&
    !(main[k - 1]?).any (·.isIn [w!"only"])
  let inCondition := lettersIn (main.drop k)
  let verbs : List Codes := [w!"is", w!"are"]
  let places := (List.range r.length).filter fun i => (r[i]?).any (·.key == [44]) && (r[i + 1]?).any (·.isIn [w!"and", w!"but", w!"while", w!"whereas"])
  -- (also the letter in front of an equation, `$c=1$`, `$g(x)=x+1$`)
  let heads (ts : List PTok) : List Codes := headLetters ts ++ (((sidesOf ts).head?.bind letterAt).map (·.1)).toList
  let goesOn (i : Nat) : Bool :=
    let named := ((r.take i).takeWhile (!·.isIn verbs)).flatMap fun x => match x with | .mt ts => heads ts | _ => []
    let part := (r.take ((places.find? (· > i)).getD r.length)).drop (i + 2)
    let new (v : Codes) : Bool := !known.contains v && !named.contains v
    (part.findSome? fun x => match x with
      | .mt ts => some ((heads ts).any fun v => new v && (relsOf ts == [.msym 61] || !inCondition.contains v))
      | _ => none).getD false ||
    (has verbs (r.take i) && match part with
      | [.mt ts] => isStatement ts && !isSignature ts && boundOnOne (fun v => named.contains v || !known.contains v) ts
      | _ => false)
  if places.all goesOn then none
  some ⟨w!"what stands behind the clause with `where` may be one more condition or a statement beside the others: put the condition first (If $B$, then $A$, where $c=1$.), and give the " ++
    w!"statement behind the clause a sentence of its own", [flat a ++ [period (posOf a)]]⟩

/-- The finding about a statement behind a clause with `where`: in `$A$, where $p$ is a prime number, and $p^2\ge4$.` it may say more of the letter, or be a second statement of the
sentence. A bound on a letter of the clause, or on one that nothing introduces, is a condition: `…, and $p>2$`, `where $a$ and $b$ are real numbers, and $a<b$`; not `$m^2\ge m$`,
which has the letter on both sides. Also the finding of `whereBehindCondition`. `known`: the letters in force. -/
def unclearWhere (known : List Codes) (toks : List PTok) : Option Unclear := do
  let is := items (sentenceBody toks)
  if starts ph!"let" is then none
  let (a, _, r) ← cutLast [ph!", where"] is
  let verbs : List Codes := [w!"is", w!"are"]
  let formula : Option Unclear := do
    let i ← (List.range r.length).find? fun i => (r[i]?).any (·.key == [44]) && (r[i + 1]?).any (·.isIn [w!"and", w!"but"])
    let named := ((r.take i).takeWhile (!·.isIn verbs)).flatMap fun x => match x with | .mt ts => headLetters ts | _ => []
    let ts ← match r.drop (i + 2) with | [.mt ts] => some ts | _ => none
    if named.isEmpty || !has verbs (r.take i) || !isStatement ts || isSignature ts then none
    if boundOnOne (fun v => named.contains v || !known.contains v) ts then none
    let v := w!"$" ++ named.headD [] ++ w!"$"
    let sentence (s : Items) : List PTok := flat s ++ [period (posOf s)]
    some ⟨w!"the formula behind the clause with `where` may be a condition on " ++ v ++ w!" or a statement of its own: write the condition with the words on " ++ v ++
      w!" (a prime number $p$ with $p>2$), or give the statement a sentence of its own", [sentence a]⟩
  formula.orElse fun _ => whereBehindCondition known a r

/-- A formula that compares one of the letters `vs` alone, `$x<1$`, `$x\ne0$`, `$0<x<a$`, `$x\in A$`, and has no letter that nothing introduces: a condition on it. -/
def comparesAlone (known vs : List Codes) (ts : List PTok) : Bool :=
  isStatement ts && !isSignature ts && !isAlso ts && (letters ts).all (fun v => vs.contains v || known.contains v) &&
    (sidesOf ts).any fun s => ((singles (formulaOf 0 s)).getD []).any vs.contains && ((singles (formulaOf 0 s)).getD []).length == 1

/-- A range behind a statement, `for $x>0$`, and what stands behind it. -/
structure RangeBehind where
  /-- The words before it, the last one first; `for` with its `all` or `every`, and the words of its noun phrase; its formula; and the words that go on with it, `and $y$` in
  `for all real numbers $x$ and $y$`, `of $A$` in `for all elements $x$ of $A$`. -/
  before : Items
  words : Items
  range : List PTok
  more : Items := []
  /-- The letters that it introduces. -/
  own : List Codes
  /-- The formulas behind it that are conditions on these letters, and whether a comma joins one of them. -/
  conds : List (List PTok)
  comma : Bool
  rest : Items

/-- Whether a statement or a condition ends in front of the words `r`. -/
def endsBefore (r : Items) : Bool := match r with
  | [] => true
  | i :: _ => i.isIn [[44], [59], w!"and", w!"but", w!"then", w!"we"]

/-- The ranges behind the statements of a sentence that introduce their letters. `known`: the letters in force. `several`: only those that go on behind their first formula, with
further objects or with the set in which they lie. -/
def rangesBehind (known : List Codes) (is : Items) (several : Bool := false) : List RangeBehind :=
  let nouns (r : Items) : Items := r.takeWhile fun x => match x with | .wd w _ => !verbWords.contains w && !goesOn.contains w && w != w!"some" | _ => false
  -- (`and $y$`, `, $b$ and $c$`, `and every real number $y$`, `of $A$`: the letters, these words, and what follows them)
  let rec objects (avoid : List Codes) : Nat → List Codes → Items → List Codes × Items × Items
    | 0, own, r => (own, [], r)
    | f + 1, own, r =>
      let sign : Items := match r with
        | i :: j :: _ => if i.key == [44] && j.key == w!"and" then [i, j] else if i.isIn [[44], w!"and"] then [i] else []
        | _ => []
      match sign, r with
      | [], i :: .mt u :: r' => if i.isIn [w!"of", w!"in"] && !isStatement u then let (o, m, q) := objects avoid f own r'; (o, i :: .mt u :: m, q) else (own, [], r)
      | [], _ => (own, [], r)
      | _, _ =>
        let r1 := r.drop sign.length
        let ws := nouns r1
        match r1.drop ws.length with
        | .mt u :: r' =>
          let new := introduces { avoid := avoid ++ own } u
          if new.isEmpty then (own, [], r) else let (o, m, q) := objects avoid f (own ++ new) r'; (o, sign ++ ws ++ .mt u :: m, q)
        | _ => (own, [], r)
  let rec conds (vs : List Codes) : Nat → Bool → Items → List (List PTok) × Bool × Items
    | 0, _, r => ([], false, r)
    | f + 1, first, r =>
      let (comma, r1) : Bool × Items := match r with | i :: r1 => if i.key == [44] then (true, r1) else (false, r) | [] => (false, r)
      let (last, r2) : Bool × Items := match r1 with | i :: r2 => if i.key == w!"and" then (true, r2) else (false, r1) | [] => (false, r1)
      match r2 with
      -- (`$φ$ for $x>0$, and $x<1$`: not one of a list)
      | .mt φ :: r3 => if !(comma || last) || (first && comma && last) || !comparesAlone known vs φ || !endsBefore r3 then ([], false, r) else
          let (l, k, r') := conds vs f false r3
          (φ :: l, comma || k, r')
      | _ => ([], false, r)
  let rec go : Nat → List Codes → Items → Items → List RangeBehind
    | 0, _, _, _ | _, _, _, [] => []
    | f + 1, said, acc, i :: r =>
      -- (the letters that the sentence introduces before: `Let $x>0$`, `for every real number $x$`)
      let next (_ : Unit) : List RangeBehind := go f said (i :: acc) r
      let behind : Bool := !(acc.isEmpty || acc.head?.any (·.isIn [[44], [59], [58], w!"that", w!"then", w!"if", w!"iff", w!"and", w!"or", w!"but", w!"have", w!"when", w!"whenever",
        w!"while", w!"whereas", w!"so", w!"hence", w!"thus", w!"therefore", w!"also", w!"moreover", w!"suppose", w!"assume", w!"only", w!"we"]))
      if i.key != w!"for" then next () else
      let ws := nouns r
      match r.drop ws.length with
      | .mt ts :: rest =>
        let own := introduces { avoid := known ++ said } ts
        if !behind then go f (said ++ own) (.mt ts :: ws.reverse ++ i :: acc) rest else
        if own.isEmpty then next () else
        let (own, more, behind) := if several then objects (known ++ said) (rest.length + 1) own rest else (own, [], rest)
        let (l, k, rest') := conds own (rest.length + 1) true behind
        (if several && more.isEmpty then [] else [{ before := acc, words := i :: ws, range := ts, more, own, conds := l, comma := k, rest := rest' }]) ++
          go f said (.mt ts :: ws.reverse ++ i :: acc) rest
      | _ => next ()
  let front : List Codes := phraseLetters (is.takeWhile fun i => !i.isIn [w!"for", w!"such", w!"with", w!"satisfying", w!"where", w!"that"])
  go (is.length + 1) (if is.head?.any (·.isIn [w!"let", w!"fix", w!"consider", w!"take", w!"given"]) then front else []) [] is

/-- `A for $x>0$ and $x<1$`, `A for $x>0$, $x\ne1$ and $x<2$`, where the range introduces `x`: the conditions behind it belong to it, `A for all $x>0$ with $x<1$`. `lists`: only
conditions behind a comma, of which the grammar would make statements, also behind several objects, `A for all real numbers $x$ and $y$, $x>0$ and $y>0$`. (`for all $x<0$ and $x>1$`
stays as it is.) -/
def rangeWithConditions (known : List Codes) (lists : Bool) (is : Items) : Option Items := do
  let rs := rangesBehind known is ++ if lists then rangesBehind known is true else []
  let r ← rs.find? fun r => !r.conds.isEmpty && (r.comma || (!lists && r.words.length == 1))
  let p := posOf r.words
  let t (k : Tok) : PTok := ⟨k, p, true⟩
  let cond : List PTok := match r.conds with
    | [φ] => φ
    | φs => formulaOf p ((φs.map fun φ => [t (.msym 40)] ++ bodyOf φ ++ [t (.msym 41)]).intersperse [t (.cmd w!"land")]).flatten
  some (r.before.reverse ++ (if r.words.length == 1 then say p ph!"for all" else r.words) ++ .mt r.range :: r.more ++ say p ph!"with" ++ .mt cond :: r.rest)

/-- Whether the letter `v` stands in a formula where none of its sums, integrals, limits, maps and sets binds it. -/
def standsFree (v : Codes) : Nat → MT → Bool
  | 0, _ => true
  | f + 1, m =>
    let go := standsFree v f
    match m with
    | .id w => w == v
    | .sub b i => MT.isWithNumeral v b i || go b || go i
    | .int lo hi b w | .bigop _ w lo hi b => go lo || go hi || (w != v && go b)
    | .limit w t b => go t || (w != v && go b)
    | .image b w d => go d || (w != v && go b)
    | .mapsto p b => !MT.mentions v 32 p && go b
    | .setOf p d cs => go d || (!MT.mentions v 32 p && cs.any go)
    | .setCond p cs => !MT.mentions v 32 p && cs.any go
    | .quant _ vs d b => !vs.contains v && (go d || go b)
    | m => m.children.any go

/-- Whether an operator binds the letter `v` in a formula, `\limsup_{t\to1}f(t)`, `\int_0^1f(t)\,dt`, `t\mapsto f(t)`, `\{t\in A:f(t)>0\}`: such a letter is none of the text.
So is the index of a limit without `as $n\to\infty$`, `a_n\to0` (`Grammar.seqLimitMT`). -/
def boundUnder (v : Codes) (ts : List PTok) : Bool :=
  let ops : List Codes := [w!"sum", w!"prod", w!"lim", w!"limsup", w!"liminf", w!"sup", w!"inf", w!"max", w!"min", w!"bigcup", w!"bigcap"]
  let rec go : List PTok → Bool
    | p :: q :: r =>
      (match p.tok with | .cmd n => ops.contains n | _ => false) && q.tok == .msym 95 &&
        (match takeGroup r with | some (g, _) => (lettersGo (g.length + 1) g).contains v | none => false) || go (q :: r)
    | _ => false
  let b := bodyOf ts
  -- (`\sum a_n` binds its index too, `Math.seriesTerms`)
  go ts || (b.any (fun t => t.tok == .cmd w!"int" || t.tok == .cmd w!"sum" || t.tok == .cmd w!"mapsto" || t.tok == .csym 123) &&
    ((Math.simplify (b.length + 1) b).bind Grammar.readFormula).any fun m => !standsFree v 64 m) ||
    (b.any (·.tok == .cmd w!"to") && ((Math.simplify (b.length + 1) b).bind Grammar.seqLimitMT).any fun m => !standsFree v 64 m)

/-- The finding about `A if C, and hence B`, `A for $x>1$, so B`: the consequence may be drawn under the condition or without it. Where `B` has a
condition of its own or names no letter of `C`, there is nothing to ask. So too `A for all $x>1$, hence B` where the letter has a meaning already, so that `B`
could be about any `x`. `avoid`: the letters in force. -/
def unclearConsequence (avoid : List Codes) (toks : List PTok) : Option Unclear :=
  let (pre, b, _) := leadOf (items (sentenceBody toks))
  go pre 4 b
where
  ends (is : Items) : List PTok := flat is ++ [period (posOf is)]
  -- (not the `n` of `\lim_{n\to\infty}a_n=0`)
  names (is : Items) (v : Codes) : Bool := is.any fun i => match i with | .mt ts => (letters ts).contains v && !boundUnder v ts | _ => false
  -- (`a` stands before the link, `r` behind it)
  about (pre a r : Items) : Option Unclear := do
    -- (`$A$ for all $x>1$, hence $B$, and $C$ for all $x>2$`: `$B$` has no range)
    let own := match cutClause r with | some (r, _, _) => r | none => r
    if (cut iffWords a).isSome || (cut (conditionWords ++ [ph!"unless", ph!"for"]) own).isSome || !startsClause r then none
    let range : Option Unclear := do
      let (x, _, y) ← cutLast [ph!"for"] a
      -- (`$A$ for all $x>1$, that is, $B$, and hence $C$`)
      let words := y.takeWhile fun i => !i.isIn [[44], [59]]
      let more := y.drop words.length
      let q := say (posOf y) ph!"for" ++ words
      -- (`$f(x)<1$ for all $x>1$, so $f(x_0)<1$` names another number)
      let keys := (q.flatMap fun i => match i with | .mt ts => namesOf ts | _ => []).map nameKey
      let same (v : Codes) : Bool := names r v && r.any fun i => match i with
        | .mt ts => (namesOf ts).any fun n => n.1 == v && (if keys.contains v then nameKey n == v else keys.contains (nameKey n))
        | _ => false
      if !startsClause x || !overAll q || !(more.isEmpty || (explanation more).isSome) || !((sayings q).any fun v => avoid.contains v.1 && same v.1) then none
      some ⟨w!"the range of the first statement may be one of its consequence too: put it first (For all $x>1$ we have $A$, and hence $B$), or begin a new sentence with `moreover` where the consequence holds without it ($A$ for all $x>1$. Moreover, $B$)",
        [ends (pre ++ q ++ say (posOf y) ph!"we have" ++ x), ends (pre ++ r)]⟩
    let (x, y) ← match cut (conditionWords ++ [ph!"unless"]) a with
      | some (x, w, y) => if w == ph!"unless" || endsEven x then none else some (x, y)
      | none => match cutLast [ph!"for"] a with
        | some (x, _, [.mt ts]) => if isStatement ts && (letters ts).all (avoid ++ lettersIn pre).contains then some (x, [.mt ts]) else none
        | _ => if range.isSome then return ← range else none
    if !startsClause x || !(lettersIn y).any (names r) then none
    let under ← addCond pre y
    some ⟨w!"the condition of the first statement may be one of its consequence too: put it first (If $C$, then $A$, and hence $B$), or begin a new sentence with `moreover` where the consequence holds without it ($A$ if $C$. Moreover, $B$)",
      [ends (under ++ x), ends (pre ++ r)]⟩
  go (pre : Items) : Nat → Items → Option Unclear
    | 0, _ => none
    | f + 1, b =>
      -- (`$A$ for all $x>1$, and it follows that $B$`, `…; we conclude that $B$`)
      let drawing : List (List Codes) := announcements.filter (·.any drawingWords.contains) ++ [ph!"we get", ph!"we obtain", ph!"in particular", ph!"consequently"]
      let links := drawnLinks ++ [ph!", and", ph!";", ph!",", ph!"and"].flatMap fun l => drawing.map (l ++ ·)
      (cut links b).bind fun (a, _, r) =>
      let r := dropComma r
      (about pre a r).orElse fun _ => go pre f r

/-- A formula without its subscripts. -/
def withoutSubscripts : Nat → List PTok → List PTok
  | 0, _ | _, [] => []
  | f + 1, t :: r => if t.tok == .msym 95 then withoutSubscripts f (((takeGroup r).map (·.2)).getD r) else t :: withoutSubscripts f r

/-- The front of a sentence that runs through a list, and the items of this list (`\item …`, `(i) …`). -/
def frontAndItems (is : Items) : List Items :=
  let numerals : List Codes := [w!"i", w!"ii", w!"iii", w!"iv", w!"v", w!"vi", w!"vii", w!"viii", w!"a", w!"b", w!"c", w!"d", w!"e", w!"f"]
  let rec go : Nat → Items → List Items → List Items
    | f + 1, i :: r, acc =>
      let marked : Bool := match i with | .ot p => p.tok == .cmd w!"item" | _ => false
      if marked then go f r ([] :: acc) else
      if i.key == [40] && r.head?.any (·.isIn numerals) && (r[1]?).any (·.key == [41]) then go f (r.drop 2) ([] :: acc) else
      match acc with
      | a :: acc => go f r ((i :: a) :: acc)
      | [] => go f r [[i]]
    | _, _, acc => (acc.map List.reverse).reverse
  go (is.length + 1) is [[]]

/-- The letters of which a formula says something without another new letter, `a` in `0<a<b`, `c` and `d` in `c,d>0`, none in `c<d`. `known`: the letters of which the sentence has said
something before. `heads`: the letters that the formula is about (`headLetters`); it may say something of these with a letter from before the sentence. `news`: the new letters of a formula. -/
def boundedAlone (news : List PTok → List Codes) (heads known : List Codes) (ts : List PTok) : List Codes :=
  let rec parts : Nat → List PTok → List (List PTok)
    | 0, p => [p]
    | f + 1, p => match splitTop isRelTok p with
      | some (l, _, r) => l :: parts f r
      | none => [p]
  let ps := parts (ts.length + 1) (bodyOf ts)
  let side (p q : List PTok) : List Codes :=
    ((listedIn p).getD []).filter fun v => (news p).contains v && (if heads.contains v then news q else letters q).all known.contains
  (ps.zip (ps.drop 1)).flatMap fun (p, q) => side p q ++ side q p

/-- The letter of another item of a list that a sentence takes for a known one, `$c$` in `\item Let $c>0$. Then …. \item Let $d>c$.` What an item introduces ends with it, so that the letter
would be any number here. `old`: the letters that the other items name, each with the number of its sentence, and whether that sentence assumes something of the letter for the rest of its
item (`Let $c>0$.`). `new`: whether a letter is new here. None is a letter of which the sentence itself says what it is (`a real number $c$`, `let $c<0$`, `if $c>1$`). And none is the letter
of a statement with a range or a condition of its own (`If $b>0$, then $-b<0$.`) in the condition of another one (`If $a<b$, then …`), or together with the letters beside which it stood
there (`for all $x<y$`). -/
def borrowed (new : Codes → Bool) (old : List (Codes × Nat × Bool)) (is : Items) : Option Codes :=
  if old.isEmpty then none else
  -- (`for all $x\ne0$`, `for all real numbers $x\ne y$`: a range introduces the letters at the head of its formula, whatever it says of them)
  let others : List Codes := [w!"with", w!"such", w!"that", w!"satisfying", w!"where", w!"whose", w!"which", w!"if", w!"when", w!"whenever", w!"then", w!"we", w!"have", w!"has", w!"holds",
    w!"hold", w!"is", w!"are", w!"of", w!"in", w!"on", w!"to", w!"and", w!"or"]
  let known := introducedIn is
  let ranged : List New := is.zipIdx.filterMap fun (i, k) => match i with
    | .mt ts =>
      let ws := (is.take k).reverse.takeWhile fun j => match j with | .wd .. => !j.isIn others | _ => false
      let heads := (listedIn ((bodyOf ts).takeWhile fun t => !isRelTok t.tok)).getD []
      if heads.isEmpty || !isStatement ts || known.any (·.place == k) || !ws.any (·.isIn [w!"for", w!"all", w!"every", w!"each", w!"any"]) then none else
      some { place := k, whole := true, asked := false, again := false, own := false, said := false, closed := false, letters := heads.map (·, false) }
    | _ => none
  let pieces := known ++ ranged
  let news (ts : List PTok) : List Codes := (letters (withoutSubscripts (ts.length + 1) ts)).filter fun v => new v && !boundUnder v ts
  let formula (x : New) : List PTok := match is[x.place]? with | some (.mt ts) => ts | _ => []
  let heads (x : New) : List Codes := x.letters.map (·.1)
  let alone : List Codes := pieces.foldl (fun before x =>
    let more := before ++ boundedAlone news (heads x) before (formula x)
    if x.noun || x.said || x.own || (news (formula x)).all (heads x ++ before).contains then more ++ heads x else more) []
  let together (ns : List Codes) (k : Nat) : Bool := ns.all fun u => old.any fun (w, k', _) => w == u && k' == k
  -- (`let $a,b>0$`, and then `let $0<a<b$`: the two letters again)
  let alone := alone ++ pieces.flatMap fun x => let ns := news (formula x)
    if ns.any alone.contains && old.any fun (_, k, _) => together ns k then ns else []
  let apart (v : Codes) (k : Nat) : Bool := pieces.any fun x => let ns := news (formula x)
    ns.contains v && (x.cond || (heads x).contains v || together ns k)
  let here : List Codes := (is.flatMap fun i => match i with | .mt ts => news ts | _ => []).eraseDups
  here.find? fun v => !alone.contains v && old.any fun (w, k, stays) => w == v && (stays || !apart v k)

/-- `borrowed` for the items of a list in one sentence (`Then the following hold: \item For every $x>1$ we have $x^2>1$. \item For all $y>x$ we have $y>1$.`): the letter that an item takes from
one before it. Not where the items are the parts of a condition or of an assumption (`Suppose that \item …`). -/
def borrowedInList (new : Codes → Bool) (is : Items) : Option Codes := match frontAndItems is with
  | front :: items =>
    let opens : List Codes := [w!"if", w!"suppose", w!"assume", w!"let", w!"whenever", w!"when", w!"such", w!"where", w!"with", w!"satisfying", w!"provided", w!"given"]
    if items.length < 2 || (front.reverse.takeWhile (!·.isIn [w!"then"])).any (·.isIn opens) then none else
    let ofFront := lettersIn front
    let new (v : Codes) : Bool := new v && !ofFront.contains v
    let named (it : Items) (k : Nat) : List (Codes × Nat × Bool) := (introducedIn it).flatMap fun x =>
      (match it[x.place]? with | some (.mt ts) => (letters ts).filter new | _ => []).map (·, k, false)
    items.zipIdx.findSome? fun (it, k) => borrowed new ((items.take k).zipIdx.flatMap fun (it, j) => named it j) it
  | [] => none

/-- The letter that only a range behind a statement introduces (`own`) and that a formula `φ` behind it takes up, `x` of `for $x>0$ and $x^2<1$`. It has the same name in both:
`$x_0>0$` and `$\tilde x>0$` are about other letters than `x`, and `$x_2>0$` about another one than `x_1`. -/
def takesUp (known own : List Codes) (range φ : List PTok) : Option Codes :=
  let new (n : Codes × List Tok) : Bool := own.contains n.1 && !known.contains (nameKey n)
  let there := (namesOf range).filter new
  let same (n : Codes × List Tok) : Bool :=
    let ns := (there.filter (·.1 == n.1)).map (·.2)
    ns.isEmpty || (if ns.any (·.length == 1) then n.2.length == 1 else ns.contains n.2)
  ((namesOf φ).find? fun n => new n && !boundUnder n.1 φ && same n).map fun n => if (nameKey n).isEmpty then n.1 else nameKey n

/-- Whether a range goes on with a formula that names its letter, `for $x>0$ and $x<a$` with an unknown `a`: this formula is no statement of its own. -/
def rangeGoesOn (known : List Codes) (is : Items) : Bool := (rangesBehind known is).any fun r => match r.rest with
  | i :: .mt φ :: r' => i.isIn [[44], w!"and"] && isStatement φ && (takesUp known r.own r.range φ).isSome && endsBefore r'
  | _ => false

/-- The finding about a formula behind a range that names the letter which only this range introduces, `$f(x)>0$ for $x>0$ and $x^2<1$`: it can be one more condition on the letter, or
a second statement. -/
def statementOrCondition (known : List Codes) (toks : List PTok) : Option Codes :=
  let is := items (sentenceBody toks)
  (rangesBehind known is ++ rangesBehind known is true).findSome? fun r => do
    let (comma, r1) : Bool × Items := match r.rest with | i :: r1 => if i.key == [44] then (true, r1) else (false, r.rest) | [] => (false, [])
    let (last, r2) : Bool × Items := match r1 with | i :: r2 => if i.key == w!"and" then (true, r2) else (false, r1) | [] => (false, r1)
    let .mt φ :: r3 := r2 | none
    let v ← takesUp known r.own r.range φ
    -- (`$x$ is positive`)
    let words : Bool := comma && (single φ).isSome && r3.head?.any (·.key == w!"is") && !(last && has [w!"for", w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided"] r3)
    if !(comma || last) || !(isStatement φ || words) || isSignature φ || isAlso φ || !(introduces { avoid := known ++ r.own } φ).isEmpty then none
    -- (a range, a condition or a verb of its own: `… and $f(x)<1$ for all $x<0$`, `… and $f(x)=0$ otherwise`)
    if !words && !endsBefore r3 then none
    -- (`…, and $f(x)<1$`: a second statement; `…, $x^2<1$` at the end: a condition, `apposedCondition`)
    if comma && last && !words && !comparesAlone known r.own φ then none
    if comma && !last && !r3.any (·.key == w!"and") then none
    some (w!"the formula behind the range names $" ++ v ++ w!"$, which only this range introduces, so that it can be one more condition on $" ++ v ++
      w!"$ or a second statement: write `for all $x$ with $x>0$ and $x^2<1$`, or put the range in front of both statements (For all $x>0$, …)")

/-- The finding about a statement behind the condition of a range that names its letter `v`. -/
def behindConditionText (v : Codes) : Codes :=
  w!"the statement behind the condition of the range names $" ++ v ++ w!"$, which only this range introduces, so that it can be one more condition on $" ++ v ++
    w!"$ or a statement of its own: write a condition without the comma (for all $x$ and $y$ with $x>1$ and $y>2$), or put the range in front of both statements (For all $x$ and $y$ with $x>1$, …)"

/-- The finding about a statement behind a range with a condition, `$x+y>0$ for all real numbers $x$ and $y$ with $x>1$, and $y>2$`: where it names a letter that only this range introduces, it can
be one more condition on the letter, or a statement of its own. Not the last one of a list of conditions, `with $x>1$, $y>2$, and $x<y$`, and not a statement that binds the letter itself,
`$a_n\to0$ as $n\to\infty$`, `$f(x)<1$ for $x<0$`, or that is about a sequence, `$(a_n)$ converges`. -/
def statementBehindCondition (known : List Codes) (toks : List PTok) : Option Codes :=
  let is := items (sentenceBody toks)
  (rangesBehind known is ++ rangesBehind known is true).findSome? fun r => do
    let cond ← match r.rest with
      | i :: j :: rest => if i.isIn [w!"with", w!"satisfying"] then some (j :: rest) else if i.key == w!"such" && j.key == w!"that" then some rest else none
      | _ => none
    let (u, _, v) ← cut [ph!", and", ph!", but", ph!", while", ph!", whereas"] cond
    let own : Items := v.takeWhile (!·.isIn [[44], [59]])
    let others : List Codes := [w!"there", w!"so", w!"hence", w!"thus", w!"therefore", w!"consequently", w!"we", w!"it", w!"particular", w!"with", w!"such", w!"some", w!"every", w!"each",
      w!"all", w!"any", w!"no"]
    if has [[44], [59]] u || has others own then none
    -- (`…, and that $f(x)=0$ if $x<0$`, `…, and moreover $f(x)=0$ if $x<0$`: these words begin another statement, and its condition is about every `$x<0$`)
    let apart : Bool := own.head?.any (·.isIn [w!"that", w!"suppose", w!"assume", w!"moreover", w!"furthermore", w!"also", w!"in"])
    let bound : List Codes := (own.zip (own.drop 1)).flatMap fun (a, b) => match b with
      | .mt ts => if a.key == w!"as" then (lettersIn [b]).take 1 else if a.isIn [w!"when", w!"whenever"] || (apart && a.key == w!"if") then lettersIn [b]
        else if a.key == w!"for" then introduces {} ts else []
      | _ => []
    let named : List Codes := own.flatMap fun i => match i with
      | .mt φ => if (sequenceLetter φ).isSome then [] else (takesUp known (r.own.filter (!bound.contains ·)) r.range φ).toList
      | _ => []
    let v ← named.head?
    some (behindConditionText v)

/-- The finding about one more condition on the letter of a range or of a condition that would be read as a statement of its own: `$D$ for all $x$ such that $nx>1$ for some positive integer $n$, $x\ne5$`,
also `, $x\ne5$ and $x\ne6$`, and `such that $x>0$, $x^2>4$ whenever $x>2$`, behind a comma alone; `such that $x>0$ and if $x>2$, then $x^2>4$`; and `$D$ whenever $x$ is a real number with $x>0$, and $x$ is irrational`. Not
`whenever $x$ is a real number with $x>0$, and $x^2>0$`, which is a second statement under the condition. -/
def conditionOnOwn (known : List Codes) (toks : List PTok) : Option Codes :=
  let is := items (sentenceBody toks)
  let conditions : List Codes := [w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"assuming"]
  let condOf (r : Items) : Option Items := match r with
    | i :: j :: rest => if i.isIn [w!"with", w!"satisfying"] then some (j :: rest) else if i.key == w!"such" && j.key == w!"that" then some rest else none
    | _ => none
  let ofRange : Option Codes := (rangesBehind known is ++ rangesBehind known is true).findSome? fun r => do
    let cond ← condOf r.rest
    if has [[59]] cond then none
    let names (φ : List PTok) : Option Codes := takesUp known r.own r.range φ
    let inner : Option Codes := do
      let (u, _, v) ← cut [ph!"and if"] cond
      if u.getLast?.any (·.key == [44]) || !has [w!"then"] v then none
      v.findSome? fun i => match i with | .mt φ => names φ | _ => none
    -- (each comma behind which such a statement stands. A range in front of its statement, `such that for all $x>0$, $f(x)>0$`, ends with its comma)
    let front (seg : Items) : Bool := seg.isEmpty || seg.head?.any (·.isIn (w!"for" :: conditions))
    let ranged (seg : Items) : Bool := !front seg && has [w!"some", w!"there", w!"all", w!"every", w!"each", w!"any"] seg
    let behind : Option Codes := (List.range cond.length).findSome? fun k => do
      if !cond[k]?.any (·.key == [44]) then none
      let before := (cond.take k).reverse.takeWhile (·.key != [44])
      let v := cond.drop (k + 1)
      let .mt φ :: rest := v | none
      let x ← names φ
      if !(isStatement φ || ((single φ).isSome && rest.head?.any (·.key == w!"is"))) then none
      if ranged before.reverse || (!front before.reverse && has conditions (rest.takeWhile (·.key != [44]))) then some x else none
    (inner.orElse fun _ => behind).map behindConditionText
  let ofNoun : Option Codes := do
    let (front, _, r) ← cut [ph!"whenever", ph!"if", ph!"when", ph!"provided that", ph!"assuming that"] is
    let subject := r.takeWhile fun i => i.isM || i.isIn [[44], w!"and"]
    let own := (lettersIn subject).filter (!known.contains ·)
    let r := r.drop subject.length
    if front.isEmpty || own.isEmpty || !r.head?.any (·.isIn [w!"is", w!"are"]) then none
    let cond ← condOf ((r.drop 1).dropWhile fun i => i matches .wd .. && !i.isIn [w!"with", w!"satisfying", w!"such"])
    let (_, _, v) ← cut [ph!", and", ph!", but"] cond
    let .mt φ :: rest := v | none
    let x ← (lettersIn [.mt φ]).find? own.contains
    let words : Bool := (single φ).isSome && rest.head?.any (·.key == w!"is") && !has (conditions ++ [w!"for", w!"there", w!"implies"]) rest
    if !(words || (comparesAlone known own φ && endsBefore rest)) then none
    some (w!"the statement behind the condition names $" ++ x ++ w!"$, which only this condition introduces, so that it can be one more condition on $" ++ x ++
      w!"$ or a second statement: write one condition (if $x$ is a real number with $x>0$ and $x\\ne1$), or put the condition in front of both statements (If $x$ is a real number with $x>0$, then …)")
  ofRange.orElse fun _ => ofNoun

/-- The finding about `$A$ if $B$ and $C$ provided that $D$`, with two different words for a condition and no comma in front of the last one: `$D$ may be a condition of `$C$` alone or of the whole statement, and
`$C$` a second condition or a second statement. Not `$A$ if $B$ and $C$ if $D$` and `$f(x)>0$ if $x>0$ and $f(x)<0$ when $x<0$`, two statements with a condition each. -/
def twoConditions (known : List Codes) (toks : List PTok) : Option Codes := do
  let (_, is, _) := leadOf (items (sentenceBody toks))
  let late : List (List Codes) := [ph!"provided that", ph!"provided", ph!"assuming that", ph!"assuming", ph!"as long as", ph!"so long as"]
  let words := late ++ [ph!"whenever", ph!"when", ph!"if", ph!"unless"]
  if has [w!"only", w!"iff", w!"exactly", w!"precisely", w!"even"] is then none
  let (a, last, _) ← cutLast words is
  let (front, first, b) ← cutLast words a
  if front.isEmpty || last.head? == first.head? || has [[44], [59], w!"then"] b then none
  -- (`$a^2$ is positive when $a>0$ and positive when $a<0$ provided that $a\ne3$`)
  let several : Bool := late.contains last && !has [w!"and", w!"or"] b && (cutLast words front).isSome
  let c : Items := match cutLast [ph!"and"] b with | some (_, _, c) => c | none => []
  let bare : Bool := match c with | [.mt φ] => isStatement φ && comparesAlone known (letters φ) φ | _ => false
  if !several && (c.isEmpty || !(late.contains last || bare)) then none
  some (w!"the condition at the end can be one of the statement behind `and` alone or of the whole statement: put it first (If $D$, then $A$ whenever $B$ and $C$), or write a sentence for each statement with its condition")

/-- The places where a sentence goes on behind a range that introduces a letter, `$x^2\ge1$ for all $x\ge1$, and`, with a statement that has a condition of its own and names this letter,
`$x^2>1$ if $x\ne1$`; behind `whenever $x\ge1$` with an equivalence, `$x^2=1$ if and only if $x=1$`. For each of them: what stands in front of the comma, the range as the words in front of a
statement (`for all $x\ge1$ we have`), and the statement. `known`: the letters in force. -/
def statementsBehindRange (known : List Codes) (toks : List PTok) : List (List PTok × List PTok × List PTok) :=
  let is := items (sentenceBody toks)
  let conditions : List Codes := [w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"assuming", w!"once"]
  let links : List Codes := [[44], [59], w!"and", w!"but", w!"while", w!"whereas", w!"so", w!"hence", w!"thus", w!"therefore", w!"consequently", w!"moreover", w!"furthermore", w!"also"]
  let binding : List Codes := [w!"for", w!"all", w!"every", w!"each", w!"any", w!"some", w!"no", w!"there", w!"exists", w!"exist"]
  let news (r : Items) : List Codes := (lettersIn r).filter (!known.contains ·)
  (List.range is.length).filterMap fun k => do
    let i ← is[k]?
    let before ← if k == 0 then none else is[k - 1]?
    if !i.isIn links || before.isIn (w!"if" :: links) then none
    let front := is.take k
    let j ← (List.range k).reverse.find? fun j => (is[j]?).any (·.isIn (w!"for" :: conditions))
    let last ← if j == 0 then none else is[j - 1]?
    let phrase := front.drop j
    let word := (phrase.head?.map (·.key)).getD []
    -- (a range in front of its statement, `If $x>1$, then $A$, and $B$`, and one of an object that there is)
    if ![w!"for", w!"whenever", w!"when"].contains word || has [w!"then", w!"we", w!"some"] phrase ||
      last.isIn ([[58], w!"that", w!"then", w!"or", w!"only", w!"exactly", w!"precisely", w!"we", w!"have"] ++ links) then none
    let tail := is.drop (k + ((is.drop k).takeWhile (·.isIn links)).length)
    let tail := (after [ph!"we have"] tail).getD tail
    let equivalence : Bool := has [w!"iff", w!"implies", w!"imply", w!"equivalent"] tail || (tail.any fun i => match i with | .mt ts => ts.any fun t => (linkSign t.tok).isSome | _ => false) ||
      (tail.zip (tail.drop 1)).any fun (a, b) => a.isIn [w!"only", w!"exactly", w!"precisely"] && b.isIn [w!"if", w!"when"]
    if !(equivalence || (word == w!"for" && has conditions tail)) then none
    -- (`for all $x>1$`, `there is $x>1$` in the statement: the letter anew)
    let anew : List Codes := (List.range tail.length).flatMap fun m => match (tail[m]? : Option Item) with
      | some (.mt ts) => if has binding ((tail.take m).reverse.takeWhile fun w => match w with | .wd .. => true | _ => false) then introduces { avoid := known } ts else []
      | _ => []
    if !(news tail).any fun v => (news phrase).contains v && !anew.contains v then none
    let p := posOf tail
    let opens : Bool := tail.head?.any (·.isIn conditions)
    let range : Items := if word == w!"for" then phrase ++ (if opens then say p [[44]] else say p ph!"we have")
      else say p ph!"if" ++ phrase.drop 1 ++ say p [[44]] ++ (if opens then [] else say p ph!"then")
    some (flat front, flat range, flat tail)

/-- The finding about `$A$ and for all $x>4$ we have $B$ if $C$`, without a comma in front of `and`, where `C` names no letter of the range: the condition may be one of the last statement alone
or of both. -/
def conditionBehindFront (toks : List PTok) : Option Codes := do
  let (_, is, _) := leadOf (items (sentenceBody toks))
  let (a, _, r) ← cutLast [ph!"and for"] is
  if a.isEmpty || (a.getLast?).any (·.isIn [[44], [59]]) || !startsClause a then none
  let (range, _, b) ← cut [ph!"we have", ph!"it holds that", ph!"one has"] r
  let iff' := cut iffWords b
  let (s, _, c) ← iff'.orElse fun _ => cut (ph!"unless" :: conditionWords) b
  let own : List Codes := range.flatMap fun i => match i with | .mt ts => headLetters ts | _ => []
  if own.isEmpty || s.isEmpty || (s.getLast?).any (·.isIn [[44], [59], w!"only", w!"exactly", w!"precisely", w!"even", w!"and", w!"except"]) || (lettersIn c).any own.contains then none
  some (if iff'.isSome then unclearIff else unclearCond)

/-- The words of which one begins a reason. -/
def reasonWords : List Codes := [w!"because", w!"since", w!"as", w!"due", w!"owing", w!"thanks", w!"view", w!"virtue", w!"light"]

/-- A statement and the range behind it with all of its words, `$x^2>1$` and `for all $x>1$`. Not `for some integer $k$`, and not a noun with `for` (`an upper bound for $A$`). -/
def rangeAtEnd (a : Items) : Option (Items × Items) := do
  let k ← (List.range a.length).find? fun k => k > 0 && (a[k]?).any (·.key == w!"for")
  let y := a.drop (k + 1)
  let ws := y.takeWhile (!·.isM)
  let .mt φ ← y[ws.length]? | none
  let others : List Codes := [w!"some", w!"which", w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"or", w!"but", w!"then", w!"so", w!"hence", w!"thus", w!"therefore",
    w!"while", w!"whereas", w!"where", w!"because", w!"since", w!"only", [59]]
  if has (others ++ verbWords) y || !(has [w!"all", w!"every", w!"each", w!"any"] ws || isStatement φ) then none
  some (a.take k, a.drop k)

/-- Whether the conditions of a range are one list, `$x>1$ and $a>0$`, `$x>1$, $a>0$, and $b>0$`. In `$x>1$, and $a>0$` and in `$x>1$ and $a>0$, and $b>0$` the last one may be a
further statement. -/
def oneList (y : Items) : Bool := match cut [ph!", and"] y with
  | some (u, _, v) => has [[44]] u && !has [w!"and"] u && !has [[44], w!"and"] v
  | none => match cut [ph!"and"] y with
    | some (_, _, v) => !has [[44]] v
    | none => true

/-- `For every real number $x>1$ we have $x^2>x$, and $x^2<x$ for $0<x<1$.`: no number lies in both ranges, so that the second one takes the place of the first one, and the
letter is still what the noun says: `…, and for every real number $x$ with $0<x<1$ we have $x^2<x$.` So it is where the second range lies in the first one (`For every integer
$n\ge1$ we have …, and … for $n\ge2$`). A range without a noun, `For $x>1$ we have …`, needs none behind it: `…, and for $0<x<1$ we have $x^2<x$`. In the other cases the sentence
stays as it is, and `Compose.read` and `unclearFront` say what it means. -/
def rangeAgain (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let links : List Codes := [w!"and", w!"but", w!"while", w!"whereas", w!"so", w!"hence", w!"thus", w!"therefore"]
  let inner : List Codes := [w!"and", w!"or", w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"implies", w!"imply", w!"for", [44], [59]]
  let every : List Codes := [w!"all", w!"every", w!"each", w!"any"]
  let rec conditions : Nat → Items → Option (Items × Items)
    | f + 1, .mt ts :: r => if !isStatement ts then none else match r with
      | a :: .mt us :: r' => if a.key == w!"and" && isStatement us then (conditions f (.mt us :: r')).map fun (c, r) => (.mt ts :: a :: c, r) else some ([.mt ts], r)
      | _ => some ([.mt ts], r)
    | _, _ => none
  let once (is : Items) : Option Items := do
    let k ← (List.range is.length).find? fun k => (is[k]?).any (·.key == w!"for") &&
      (k == 0 || (is[k - 1]?).any (·.isIn ([44] :: w!"then" :: w!"that" :: links))) && !(ownFront (is.drop k)).isEmpty
    let pre := ownFront (is.drop k)
    let b := is.drop (k + pre.length)
    let j ← pre.findIdx? (·.isM)
    let .mt ts ← pre[j]? | none
    let [v] := headLetters ts | none
    -- (`for all real numbers $x>0$ and $y>0$`: the second phrase would have to say what `y` is, too)
    if (pre.flatMap fun i => match i with | .mt us => headLetters us | _ => []).eraseDups != [v] then none
    let noun := (pre.take j).any fun i => !i.isIn (w!"for" :: every)
    -- (`for every $x\in\mathbb{R}$ with $x>0$`: the set takes the place of the noun)
    let set := !noun && j + 1 < pre.length && match splitTop isRelTok (bodyOf ts) with
      | some (_, r, _) => r.tok == .cmd w!"in"
      | none => false
    let name ← (sidesOf ts).find? fun s => singles (formulaOf 0 s) == some [v]
    let first := rangeOf (if set then pre.take 1 ++ pre.drop (j + 1) else pre)
    (List.range b.length).reverse.findSome? fun t => do
      if !(b[t]?).any (·.key == w!"for") then none
      let r := b.drop (t + 1)
      let r := if r.head?.any (·.isIn every) then r.drop 1 else r
      let (cs, rest) ← conditions (r.length + 1) r
      if !(rest.isEmpty || rest.head?.any (·.isIn [[44], [59]])) then none
      -- (the statement in front of it, behind a comma)
      let i ← (List.range t).reverse.find? fun i => i > 0 && (b[i - 1]?).any (·.isIn ([44] :: links))
      if !((b.take i).reverse.dropWhile (·.isIn links)).head?.any (·.key == [44]) then none
      let a := (b.drop i).take (t - i)
      if !startsClause a || has inner a then none
      -- (`…, and for every $x<0$ we have …, and … for $x<-1$`: the range of the statement before)
      if (List.range i).any fun m => (b[m]?).any (·.key == w!"for") && (sayings (ownFront (b.drop m))).any (·.1 == v) then none
      let own := rangeOf ((b.drop t).take 1 ++ cs)
      -- (`For every real number $x$ …, and … for $x<0$`: one more condition. `for $x\in[1,5]$` would be a phrase of its own, and not say that `x` is an integer)
      if first.alts.all (·.isEmpty) && !inInterval v cs then none
      if !own.alts.any (fun a => a.any (·.1 == v)) || !(first.apart own || first.within [v] own) then none
      -- (`for every $x\in[0,1]$ with $x\ne0$`, and `for $x>1$`)
      if set && (rangeOf (pre.take 1 ++ [.mt ts])).apart own then none
      let p := posOf (b.drop t)
      let words := say p ph!"for" ++ (pre.take j).drop 1
      let front := if noun then words ++ [fm p name] ++ say p ph!"with" ++ cs else if set then words ++ [.mt ts] ++ say p ph!"with" ++ cs
        else (b.drop t).take (b.length - t - rest.length)
      some (is.take (k + pre.length + i) ++ front ++ say p ph!"we have" ++ (after [ph!"we have that", ph!"we have"] a).getD a ++ rest)
  let rec go : Nat → Items → Items
    | 0, is => is
    | f + 1, is => match once is with | some is => go f is | none => is
  let is := items body
  let new := go 6 is
  if new.length == is.length then toks else flat new ++ toks.drop body.length

/-- `If $n$ is even, then $n^2$ is even, and if $n$ is odd, then $n^2$ is odd, for every integer $n$.`, where nothing else introduces the letters of the first condition: the range at the end is
about all that stands before it, and stands in front, `For every integer $n$, if …`. `known`: the letters in force. -/
def rangeOfIfs (known : List Codes) (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  let b := (afterOpening is).getD is
  let b := ((after [ph!"then"] b).map dropComma).getD b
  if !b.head?.any (·.key == w!"if") || !((b.zip (b.drop 1)).any fun (x, y) => x.isIn [[44], w!"and", w!"but", w!"while", w!"whereas"] && y.key == w!"if") then toks else
  match (List.range b.length).reverse.find? fun j => (b[j]?).any (·.key == w!"for") with
  | none => toks
  | some j =>
    let range := b.drop j
    let vs := phraseLetters range
    -- (`for all real numbers $x$ and $y$`)
    let more : Bool := (range.zip (range.drop 1)).any fun (x, y) => x.isIn [w!"and", [44]] && match y with | .mt ts => isStatement ts | _ => true
    if !overAll range || more || has [[59], w!"or", w!"if", w!"iff", w!"we", w!"then", w!"where", w!"when", w!"whenever"] range || vs.isEmpty || vs.any known.contains ||
        !vs.all (lettersIn (ownFront b)).contains then toks else
    flat (is.take (is.length - b.length) ++ range ++ say (posOf range) ph!"," ++ dropCommaEnd (b.take j)) ++ toks.drop body.length

/-- `If $n$ is an even integer, then $n^2$ is even, and if $n$ is an odd integer, then $n^2$ is odd.`, where nothing else introduces `n`: each condition says what its letter is, as `for every
even integer $n$` does, and stands in its place. -/
def nounIfs (known : List Codes) (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  let others : List Codes := [[59], w!"or", w!"iff", w!"only", w!"unless", w!"when", w!"whenever", w!"for", w!"where", w!"every", w!"each", w!"all", w!"any", w!"there", w!"suppose",
    w!"assume", w!"let", w!"called", w!"implies"]
  let rec go : Nat → Items → Option (List Codes × Items)
    | 0, _ => none
    | _ + 1, [] => some ([], [])
    | f + 1, i :: r => if i.key != w!"if" then (go f r).map fun (vs, r) => (vs, i :: r) else match r with
      | .mt ts :: be :: a :: np => do
        let [v] ← singles ts | none
        if !be.isIn [w!"is"] || !a.isIn [w!"a", w!"an"] then none
        let ws := np.takeWhile fun x => !x.isIn [[44], w!"then"]
        if ws.length < 2 || !ws.all (fun x => match x with | .wd .. => !x.isIn [w!"with", w!"such", w!"that", w!"which", w!"of", w!"and", w!"in"] | _ => false) then none
        let rest := np.drop ws.length
        let rest := (after [ph!", then", ph!"then", ph!","] rest).getD rest
        let (vs, r) ← go f rest
        some (v :: vs, say i.pos ph!"for every" ++ ws ++ [.mt ts] ++ say i.pos ph!"," ++ r)
      | _ => none
  if has others is || (is.filter (·.key == w!"if")).length < 2 then toks else match go (is.length + 1) is with
    | some (v :: vs, r) => if vs.all (· == v) && !known.contains v then flat r ++ toks.drop body.length else toks
    | _ => toks

/-- The finding about a reason at the end of a sentence with several statements. -/
def reasonText : Codes :=
  w!"the words do not say of which statement the reason at the end is one: put the condition first (If $x>1$, then $x^2>1$, because $x>0$), or give the reason in a sentence of its own"

/-- `A if B, because C`: the reason is one of `A` under the condition, `A, because C, if B`, as in `If B, then A, because C`. Behind `A if and only if B` and `A, or B`, it is one of
the whole statement, `Since C, A if and only if B`. (Where it stands, it would be read with the condition alone, `B` and `C`.) Behind several statements the words do not say
which of them it is about. A reason in words states nothing. A reason that names a letter of the range behind `A` holds in this range: `$x^2>1$ for $x>1$, because $x>0$` is `for
$x>1$ we have $x^2>1$, because $x>0$`. `known`: the letters in force; the result is `none` where the reason stays in its place. -/
def reasonOutside (known : List Codes) (toks : List PTok) : Except Codes (Option (List PTok)) :=
  let body := sentenceBody toks
  let is := items body
  if has [w!"suppose", w!"assume", w!"let", w!"called", w!"call", w!"say", w!"said"] is then .ok none else
  -- (`Note that $A$ or $B$, because $C$`: the words in front stay where they are)
  let (words, is) := frontAndStatement is
  let (pre, b) := front 4 is
  let pre := words ++ pre
  let conditions : List (List Codes) := ph!"unless" :: ph!"iff" :: conditionWords
  -- (`$n$ is even or $n+1$ is even`, `$n$ is even and $n+1$ is odd`, `one of $n$ and $n+1$ is even`)
  let joinsInside (c : Items) : Bool := has [w!"or", w!"either", w!"neither", w!"and", w!"implies", w!"imply"] c
  -- (`A, because C, for $x>1$ and $a>0$`: the reason, and the range behind it)
  let listBehind (c : Items) : Option (Items × Items) := (rangeAtEnd c).filter fun (c', y) => c'.getLast?.any (·.key == [44]) && has [[44], w!"and"] y
  let reasonAt (i : Nat) : Option (Items × Items × Bool) := do
    let (a, r) := (b.take i, b.drop i)
    let comma := a.getLast?.any (·.key == [44])
    let of' := (after [ph!"because of", ph!"due to", ph!"thanks to", ph!"owing to", ph!"in view of", ph!"by virtue of", ph!"in light of"] r).map fun c =>
      (after statementNouns c).getD c
    let c ← match of' with
      | some c => if onlyFormulas c then some c else none
      | none =>
        let because := after [ph!"because", ph!"since", ph!"which holds because", ph!"which holds since", ph!"which is true because", ph!"which is true since",
          ph!"which follows because", ph!"which follows since"] r
        let as' := if comma then (after [ph!"as"] r).bind fun c => if asReason c then some c else none else none
        -- (`because $n$ is even or $n+1$ is even`: the words state nothing, and what they join is no part of the statement)
        (because <|> as').bind fun c => if startsClause c && (factual c || joinsInside c) then some c else none
    if !startsClause (dropCommaEnd a) then none else
    -- (as `A for $x>1$ and $a>0$, because C`)
    match listBehind c with
    | some (c', y) => if comma && (cutLast conditions a).isNone then some (dropCommaEnd a ++ y ++ [a.getLast!], dropCommaEnd c', true) else some (a, c, false)
    | none => some (a, c, false)
  match (List.range b.length).findSome? reasonAt with
  | none => .ok none
  | some (a, c, moved) =>
    let comma := a.getLast?.any (·.key == [44])
    let a := dropCommaEnd a
    let p := posOf c
    let ends (ws : List Codes) (x : Items) : Bool := x.getLast?.any (·.isIn ws)
    let made (is : Items) : Except Codes (Option (List PTok)) := .ok (some (flat is ++ toks.drop body.length))
    let unclear : Except Codes (Option (List PTok)) := .error reasonText
    -- (`…, because C, and D`)
    let alone : Bool := (listBehind c).isNone && match behindCondition false c with | some (_, []) => true | _ => false
    -- (`We have $A$, because $C$` is `Since $C$, we have $A$`: these words stay in front of the statement)
    let stated : List (List Codes) := statedWords ++ statedWords.map (· ++ ph!"that")
    let k := ((List.range pre.length).find? fun k => stated.contains ((pre.drop k).map (·.key))).getD pre.length
    -- (`Since $B$, $A$, because $C$`: two reasons cannot stand in front)
    let whole : Except Codes (Option (List PTok)) := if !alone then unclear else
      if has [w!"since", w!"because"] (pre.take k) || (match pre.take k with | .wd w _ :: r => w == w!"as" && asReason r | _ => false) then .error (w!"this statement has a reason in front of it and another one behind it: give one of them in a sentence of its own") else
      made (pre.take k ++ say p ph!"since" ++ c ++ say p ph!"," ++ pre.drop k ++ a)
    -- (`…, because $n$ is even or $n+1$ is even`, `because $x\in A$ implies $x\in B$`, `because one of $n$ and $n+1$ is even`: the word joins what the reason says, and nothing
    -- to the statement. `because $x>1$ and $y>0$` are two claims, wherever the second one stands)
    -- (`The prime $p$ is odd, because $p=2$ if $p$ is even`: a condition of the reason alone. Behind a comma, `because $x>1$, if $x>0$`, it is one of the whole sentence)
    let conditional : Bool := (cut (ph!"only if" :: ph!"unless" :: conditionWords) c).any fun (x, _, _) => startsClause x && !x.getLast?.any (·.key == [44])
    let joined : Bool := conditional || !factual c || has [w!"or", w!"either", w!"neither", w!"implies", w!"imply"] c ||
      (cut [ph!"one of", ph!"two of", ph!"all of", ph!"none of", ph!"some of", ph!"each of", ph!"any of", ph!"both"] c).any fun (_, _, r) => has [w!"and"] r
    let here : Except Codes (Option (List PTok)) := if joined then unclear else .ok none
    let formulas (x : Items) : List (List PTok) := x.filterMap fun i => match i with | .mt ts => some ts | _ => none
    -- (the names that a range is about: `x` and `y` in `$x,y\in A$`, and in `$x>a$` the new one of the two)
    let aboutOf (y : Items) : List (Codes × List Tok) := (formulas y).flatMap fun φ =>
      let ns := namesGo (φ.length + 1) ((bodyOf φ).takeWhile fun t => ![w!"in", w!"subset", w!"subseteq", w!"subsetneq"].any (t.tok == .cmd ·))
      let new := ns.filter fun n => !known.contains (nameKey n)
      if new.isEmpty then ns else new
    -- (the range at the end of a statement, and the names that the reason shares with it; `because $x^2>1$ for all $x>1$` binds its own letters)
    let said := if has [w!"all", w!"every", w!"each", w!"any"] c then [] else (formulas c).flatMap namesOf
    let ranged (x : Items) : Option (Items × Items × List (Codes × List Tok)) := (rangeAtEnd (dropCommaEnd x)).map fun (s, y) =>
      (dropCommaEnd s, y, said.filter (aboutOf y).contains)
    let below (x : Items) : Bool := (ranged x).any fun (_, _, shared) => !shared.isEmpty
    match cutLast conditions a with
    | some (x, w, y) =>
      let iff : Bool := w == ph!"iff" || ends [w!"exactly", w!"precisely", w!"just"] x || (ends [w!"only"] x && ends [w!"and"] x.dropLast)
      if !iff && ends [w!"only", w!"even", w!"not", w!"except"] x then .ok none else
      match behindCondition false y with
      | none => unclear
      -- (`A if B, and D, because C`: a reason for `D`)
      | some (_, more@(_ :: _)) => if has [w!"or"] more then unclear else here
      | some (_, []) =>
        if below x || below y then unclear else
        if iff then whole else
        let s := dropCommaEnd x
        let plain : Bool := alone && startsClause s && (clausesOf s).length == 1 && !has (w!"then" :: w!"only" :: [59] :: sideLinks) s
        -- (`$n^2\ge n$ if $n\ge0$, because $n\ge1$ or $n=0$`: the parts of the reason stand at the end of the sentence, where the words behind them cannot join them)
        let choice : Bool := !conditional && factual c && [ph!"if", ph!"when", ph!"whenever"].contains w && !has [w!"neither", w!"implies", w!"imply", w!"and"] c &&
          (cut [ph!"or"] c).any fun (u, _, v) => startsClause u && startsClause v
        if plain && joined && choice then made (pre.take k ++ say p ph!"if" ++ y ++ say p ph!", then" ++ pre.drop k ++ s ++ say p ph!", because" ++ c) else
        if !plain || joined then unclear else
        made (pre ++ s ++ say p ph!", because" ++ c ++ say p ph!"," ++ say p w ++ y)
    | none =>
      let either : Unit → Except Codes (Option (List PTok)) := fun _ => if joined then whole else if !has [w!"or"] a then .ok none else if comma then whole else unclear
      match ranged a with
      | none => either ()
      | some (s, y, shared) =>
        let list := has [[44], w!"and"] y
        if moved && !oneList y then unclear else
        -- (`for $x>1$ and $a>0$, because $b>0$`: no further condition)
        if shared.isEmpty then (if list && !has [w!"or"] a then whole else either ()) else
        -- (`for all $x>1$, because $x>0$` about a new letter `x`: read where it stands)
        if !(lettersIn s).any (fun v => shared.any (·.1 == v)) || (has [w!"all", w!"every", w!"each", w!"any"] y && !shared.any fun n => known.contains (nameKey n)) then here else
        -- (`$x+a>1$ for $x>1$, and $a<3$, because $a>-1$`: a reason for the statement behind the range)
        if !oneList y then (if (cut [ph!", and"] y).any fun (_, _, v) => shared.all ((formulas v).flatMap namesOf).contains then here else unclear) else
        -- (each formula of a list says something of a letter of the statement)
        let about (φ : List PTok) : Bool := ((singles φ).getD []).any (lettersIn s).contains ||
          (isStatement φ && (sidesOf φ).any fun t => ((singles (formulaOf 0 t)).getD []).any (lettersIn s).contains)
        if !alone || joined || !startsClause s || (clausesOf s).length != 1 || has (w!"and" :: w!"then" :: w!"only" :: [59] :: sideLinks) s || (list && !(formulas y).all about) then unclear else
        let we : Items := match s with | [.mt _] => say p ph!"we have" | _ => if starts ph!"we" s then [] else say p ph!","
        -- (`We have $x+a>1$, because $a>-1$, for $x>1$ and $a>0$`: `we have` is said behind the range)
        made (pre.take k ++ y ++ we ++ s ++ say p ph!", because" ++ c)

/-! ### The sentence without its reason

A reason changes nothing in what the statement beside it claims, nor in what the words leave open: `$A$ if and only if $B$, because $C$.` claims `$C$`, and what `$A$ if and only if $B$.` claims.
The forms that know a reason group the words of the statement in their own way, so the reading of a sentence is compared with the one of the sentence without its reason
(`Doc.compileReasoned`). The same holds for the words that open a sentence, and `$A$, that is, $B$` claims what `$A$` does. -/

/-- A sentence without its reason. `said`: the sentence without it; `reason`: `Then $C$.`, where a formula of the reason says something (a reason in words claims nothing); `names`: the letters of the
reason; `own`: the letters that the statement introduces itself and, for a reason at the end, those of its conditions: a reason that names one of them says nothing outside of the statement. `start`, `stop`:
the place of the reason in the source. `asks`: the finding where the two readings differ. `groups`: whether the statement has words that can be grouped in more than one way. `again`: the reason
introduces a letter again that the statement names, or the other way round (`Since $x>1$ for every $x\in A$, $x^2>1$.`): which one is meant is not for the two readings to say. -/
structure Reasoned where
  said : List PTok
  reason : Option (List PTok)
  names : List Codes
  own : List Codes
  start : Nat
  stop : Option Nat
  asks : Codes
  groups : Bool
  again : Bool

/-- Words of a statement that has a condition, a range, or several parts. -/
def groupingWords : List Codes := [w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"assuming", w!"for", w!"every", w!"all", w!"each", w!"any", w!"some", w!"there", w!"no", w!"not",
  w!"either", w!"neither", w!"both", w!"and", w!"or", w!"but", w!"while", w!"whereas", w!"with", w!"without", w!"where", w!"exactly", w!"precisely", w!"implies", w!"imply", w!"that", w!"so", w!"hence",
  w!"such", w!"between", w!"except", [44], [59]]

/-- What a reason says, from the word on with which it begins. `comma`: whether a comma stands in front of it (`, as $x>0$`). -/
def reasonAt (comma : Bool) (r : Items) : Option Items :=
  match after [ph!"because of", ph!"due to", ph!"thanks to", ph!"owing to", ph!"in view of", ph!"by virtue of", ph!"in light of"] r with
  | some c => some ((after statementNouns c).getD c)
  | none => match after [ph!"which holds because", ph!"which holds since", ph!"which is true because", ph!"which is true since", ph!"which follows because", ph!"which follows since",
      ph!"because", ph!"since"] r with
    | some c => some c
    | none => if comma then (after [ph!"as"] r).filter asReason else none

/-- The formulas behind the words that begin a condition or a range: `$x>1$` of `$x^2>1$ if $x>1$`. Not behind `if and only if`. -/
def conditionFormulas : Nat → Bool → Items → Items
  | 0, _, _ | _, _, [] => []
  | f + 1, on, i :: r =>
    match (iffWords ++ [ph!"only if", ph!"only when"]).find? (starts · (i :: r)) with
    | some p => conditionFormulas f false ((i :: r).drop p.length)
    | none =>
      if i.isIn [w!"then", w!"we", w!"there", [59]] then conditionFormulas f false r
      else if i.isIn [w!"for", w!"if", w!"when", w!"whenever", w!"unless", w!"provided", w!"assuming", w!"given", w!"once", w!"long"] then conditionFormulas f true r
      else if i.key == [44] then conditionFormulas f (on && r.head?.any (·.isM)) r
      else if on && i.isM then i :: conditionFormulas f on r else conditionFormulas f on r

/-- The letters that a statement introduces itself. -/
def introducedLetters (is : Items) : List Codes := (phraseLetters is ++ quantified is ++ (introducedIn is).flatMap fun x => x.letters.map (·.1)).eraseDups

/-- Words behind a comma with which a reason goes on: `Since the function is continuous, and the set is compact, $A$`, `Since $n$, which is positive, …`. -/
def reasonGoesOn (r : Items) : Bool := r.head?.any (·.isIn [w!"which", w!"whose", w!"who", w!"whom", w!"where", w!"and", w!"or", w!"but", w!"nor", w!"that", w!"while", w!"whereas", w!"so", w!"hence",
  w!"thus", w!"not", w!"namely", w!"because", w!"since"])

/-- The reason and the statement of `R, $A$` (the words behind `since`). The words behind a comma belong to the reason where they go on with it: another clause or a formula of a list
(`$x>0$, $y>0$ and $z>0$, we have $A$`), or a relative clause. All others belong to the statement: `the rationals are dense, between any two real numbers there is a rational number`. -/
def reasonAndStatement (r : Items) : Option (Items × Items) :=
  let commas := (List.range r.length).filter fun i => i > 0 && (r[i]?).any (·.key == [44])
  let behind (i : Nat) : Items := let b := r.drop (i + 1); (after [ph!"then"] b).getD b
  let other (i : Nat) : Bool := !(startsClause (behind i) || (behind i).head?.any (·.isM) || reasonGoesOn (behind i))
  match reasonAhead r with
  | some (x, y) => match commas.find? fun i => i < x.length && other i with
    | some i => some (r.take i, behind i)
    | none => some (x, y)
  | none =>
    -- (a reason in words ends with the first comma: `Since squaring keeps the order, $a>1$ and $a<3$ if and only if …`. Not `Since squaring keeps the order, not always, $x^2>0$.`)
    let goesOn (i : Nat) : Bool := reasonGoesOn (behind i) && !(behind i).head?.any (·.isIn [w!"not", w!"nor"])
    (commas.find? fun i => if factual (r.take i) then other i else !goesOn i).map fun i => (r.take i, behind i)

/-- The sentence without the reason at its end or in front of its statement. None for a sentence without a reason, for an assumption and for a definition, and where the words go on behind the
reason. `known`: the letters in force. -/
def withoutReason (known : List Codes) (toks : List PTok) : Option Reasoned := do
  let body := sentenceBody toks
  let is := items body
  if has [w!"suppose", w!"assume", w!"supposing", w!"let", w!"called", w!"call", w!"say", w!"said", w!"denote", w!"denotes", w!"denoted", w!"write", w!"define", w!"defined"] is then none
  let tail := toks.drop body.length
  let then' (x : Items) : List PTok := flat (say (posOf x) ph!"then" ++ x) ++ tail
  -- (words that belong to the reason: `, and because $C$`, `precisely because $C$`)
  let joining : List Codes := [w!"and", w!"or", w!"but", w!"then", w!"that", w!"hence", w!"so", w!"thus", w!"therefore", w!"if", w!"iff", w!"when", w!"whenever", w!"not", w!"only", w!"just", w!"simply",
    w!"precisely", w!"exactly", w!"partly", w!"is", w!"are", w!"was", w!"be", w!"also", w!"now", w!"moreover", w!"which", w!"for", w!"where", w!"with", w!"unless", [59]]
  let atEnd : Option (Nat × Items) := (List.range is.length).findSome? fun i =>
    if i == 0 then none else
    let a := is.take i
    (reasonAt (a.getLast?.any (·.key == [44])) (is.drop i)).bind fun c => if c.isEmpty || (dropCommaEnd a).getLast?.all (·.isIn joining) then none else some (i, c)
  -- (`$A$, because $C$, and $D$`, `$A$, because $C$, if $B$`)
  let ends (c : Items) : Bool := !has [[59], w!"then"] (if c.head?.any (·.isIn [w!"if"]) then [] else c) &&
    -- (`For every $x>1$, because $x^2>1$, we have $x^2-1>0$.`)
    !((List.range c.length).any fun j => (c[j]?).any (·.key == [44]) && statedWords.any (starts · (c.drop (j + 1)))) &&
    (match behindCondition false c with | some (_, []) => true | _ => false) &&
    (cut ((w!"for" :: ph!"if when whenever unless provided assuming").map ([[44], ·])) c).isNone
  match atEnd with
  | some (i, c) =>
    if !ends c then none
    let a := dropCommaEnd (is.take i)
    -- (`For $x>1$, since squaring keeps the order, $x^2>1$.`: only a range stands in front of the reason)
    let lead := withoutOpenings 4 a
    if lead.head?.any (·.isIn [w!"for", w!"given", w!"if", w!"when", w!"whenever"]) && !has ([[44], w!"then"] ++ verbWords) lead &&
      !(List.range lead.length).any fun j => statedWords.any (starts · (lead.drop j)) then none
    some { said := flat a ++ tail, reason := if factual c then some (then' c) else none, names := lettersIn c, own := introducedLetters a ++ lettersIn (conditionFormulas (a.length + 1) false a)
           start := posOf (is.drop i), stop := tail.head?.map (·.pos), asks := reasonText, groups := has groupingWords a
           again := (introducedLetters c).any (lettersIn a).contains }
  | none =>
    let lead := withoutOpenings 4 is
    let opening := if lead.length < is.length then is.take (is.length - lead.length) else say (posOf is) ph!"then"
    let made (why a : Items) (states : Bool) : Option Reasoned :=
      let gives := (phraseLetters why ++ quantified why).filter (!known.contains ·)
      -- (`Since $n=2k$ for some integer $k$, $n+2=2(k+1)$ is even.`)
      if a.isEmpty || (lettersIn a).any gives.contains then none else
      some { said := flat (opening ++ a) ++ tail, reason := if states && factual why then some (then' why) else none, names := lettersIn why, own := (introducedLetters a).filter (!known.contains ·)
             start := posOf lead, stop := some (posOf a), asks := unclearBehindReason, groups := has groupingWords a || has [[44]] why
             again := (phraseLetters why ++ quantified why).any (lettersIn a).contains || (introducedLetters a).any fun v => known.contains v && (lettersIn why).contains v }
    match after [ph!"for this reason", ph!"for these reasons", ph!"for this purpose"] lead with
    | some r => made [] (dropComma r) false
    | none => match lead with
      | .wd w _ :: r =>
        if w == w!"since" || w == w!"because" || (w == w!"as" && asReason r) then (reasonAndStatement (dropComma r)).bind fun (why, a) => made why a true else none
      | _ => none

/-- Whether a formula alone introduces the letter `v` in a sentence: `Let $a>-1$.`, `Fix $q\ge2$, $M>0$ and $L>0$.`, `for all $n\ge1$`. -/
def byFormulaAlone (v : Codes) (is : Items) : Bool :=
  (List.range is.length).any fun k => match is[k]? with
    | some (.mt ts) => (headLetters ts).contains v && !(is[k + 1]?).any (·.isIn [w!"be", w!"denote"]) &&
        ((is.take k).reverse.dropWhile fun i => i.isM || i.isIn [[44], w!"and"]).head?.any
          (·.isIn [w!"let", w!"fix", w!"take", w!"choose", w!"consider", w!"given", w!"for", w!"all", w!"every", w!"each", w!"any"])
    | _ => false

/-- Whether `that is` between the words `a` and `r` says again a condition or a range that goes on behind it, `If $x>0$, $y>0$, and $x+y<1$, that is, $x<1-y$, then $x<1$.`: what stands in front
of it is no statement. -/
def insideCondition (a r : Items) : Bool :=
  let ifs : List Codes := [w!"if", w!"whenever", w!"when", w!"provided", w!"unless", w!"since", w!"because", w!"given"]
  let behind := (a.reverse.takeWhile (!·.isIn (w!"for" :: ifs))).reverse
  let claimed : Bool := (List.range behind.length).any fun k => claimOpenings.any (starts · (behind.drop k))
  -- (`If $x>0$, $y>0$, and $x+y<1$, that is, if $x<1-y$, then $x<1$.`: a list of conditions, and not `If $x>1$, $x^2>1$, that is, if $x>1$, then $x^2-1>0$.`)
  let listed : Bool := (behind.filter (·.key == [44])).length + (if has [w!"and"] behind then 1 else 0) ≥ 2
  let own := (if listed && r.head?.any (·.isIn ifs) then r.drop 1 else r).takeWhile (!·.isIn ifs)
  let closes : Bool := (List.range own.length).any fun k =>
    ((own[k]?).any (·.key == w!"then") && !(k > 0 && (own[k - 1]?).any (·.key == w!"and"))) || ((own[k]?).any (·.key == [44]) && claimOpenings.any (starts · (own.drop (k + 1))))
  behind.length < a.length && !has [w!"then"] behind && !claimed && closes

/-- `$A$.` of `$A$, that is, $B$.`, and the place of `that is`. Not for an assumption and a definition, of which the restatement counts, nor for one case of several, nor inside a condition
(`insideCondition`). -/
def beforeThatIs (toks : List PTok) : Option (List PTok × Nat) := do
  let is := items (sentenceBody toks)
  let is := match thatIsStep is with | [[s]] => s | _ => is
  let (a, _, r) ← cut [ph!", that is ,"] is
  let a := dropCommaEnd a
  if a.isEmpty || r.isEmpty || has [w!"suppose", w!"assume", w!"supposing", w!"assuming", w!"let", w!"called", w!"call", w!"say", w!"said", w!"denote", w!"denotes", w!"denoted", w!"write", w!"define",
      w!"defined", w!"either", w!"contrary"] a || insideCondition a r then none
  some (flat a ++ [period (posOf r)], posOf r)

/-- The sentence without the words that open it, `For $x>1$ we have $A$, and $B$ for $x\le1$.` of `Hence for $x>1$ …`, where two of its statements can have a range or a condition of their own: what the
words leave open then does not depend on such a word. Not behind `Conversely`, which says something of the conditions. -/
def withoutOpening (toks : List PTok) : Option (List PTok) :=
  let body := sentenceBody toks
  let is := items body
  let lead := withoutOpenings 4 is
  let ranges := lead.filter (·.isIn [w!"for", w!"if", w!"when", w!"whenever", w!"unless", w!"provided"])
  if lead.length == is.length || lead.isEmpty || ranges.length < 2 || has [w!"conversely", w!"recall"] (is.take (is.length - lead.length)) || !has [w!"and", w!"but", w!"while", w!"whereas", [59]] lead then none else
    some (flat lead ++ toks.drop body.length)

/-- `A for every NP` as `for every NP, A`. Not if `A` says that something exists (`has a zero`, `there is`,
a letter of its own): which of the two comes first is then the author's to say. A formula after `for` that
bounds its letters or says where they lie (`for $x>0$`, `for $1\le i\le n$`, `for $x\in A$`) is `for all $x>0$`.
`known`: the letters that the text before the clause binds, or none where that is not looked at. -/
def binderFirst (c : Ctx) (known : Option (List Codes)) (b : Items) : Option Items := do
  let words := [ph!"for all", ph!"for every", ph!"for each", ph!"for any"]
  let (a, q, r) ← match cutLast words b with
    | some (a, _, r) => some (a, (b.drop a.length).take 2, r)
    | none => match cutLast [ph!"for"] b with
      | some (a, _, r) =>
        -- (a range, or several, `for $x\in A$ and $y\in B$`, each of new letters)
        let range (i : Item) : Bool := match i with | .mt ts => isStatement ts && !(introduces c ts).isEmpty | _ => false
        (match r with
        | [x] => if range x then some (a, say (posOf r) ph!"for all", r) else none
        | [x, w, y] => if range x && w.key == w!"and" && range y then some (a, say (posOf r) ph!"for all", r) else none
        | _ => none)
      | none => none
  -- (`$e$ is the element of $G$ with $ex=x$ for $x\in G$`: the range stays where it is)
  if describes (match r.find? (·.isM) with | some (.mt ts) => headLetters ts | _ => []) a then
    return ← (if (b[a.length + 1]?).any (·.isM) then some (a ++ withAll (b.drop a.length)) else none)
  -- (`every integer $n$ satisfies $k<n+1$ for every integer $k<n$`: the range is about the object of the statement)
  if (phraseLetters a).any (lettersIn r).contains then none
  -- (`no integer $n$ satisfies $n<k$ for every integer $k$`: there is none with this for all the `k`)
  if subjectKind a == .count then none
  -- (`all integers $x$ satisfy $x<y$ for all sufficiently large integers $y$`: how large may depend on `x`)
  if subjectKind a == .each && (r.takeWhile (!·.isM)).any (·.isIn [w!"sufficiently", w!"large", w!"small", w!"almost", w!"but", w!"finitely"]) then none
  -- (`$x^3>0$, with $x^3\ge1$ for all $x\ge1$`: the range is one of the words behind `with`)
  if endsInWith a then none
  if opensStatement a r || !startsClause a || has [w!"there", w!"some", w!"exists", w!"exist", w!"if", w!"iff", w!"or", w!"then", w!"unless", w!"such", w!"when", w!"whenever", w!"equality", w!"many", [59]] a then none
  if (List.range a.length).any fun k => (a[k]?).any (·.isIn [w!"a", w!"an", w!"one", w!"two"]) && !(k ≥ 1 && (a[k - 1]?).any (·.isIn [w!"is"])) then none
  if let some ls := known then
    if (lettersIn a).any fun l => !(ls ++ lettersIn r).contains l then none
  if !r.any (·.isM) || has [w!"if", w!"iff", w!"when", w!"whenever", w!"then", w!"where", w!"provided", w!"unless", [59]] r then none
  -- (`$x>0$ for all real numbers $x$ with $x>3$ and every $y\in B$ is negative`: two statements)
  if (r.takeWhile fun i => !i.isIn [w!"that", w!"which", w!"whose", w!"where", w!"such"]).any (·.isIn verbWords) then none
  -- (`Suppose that $f(x)\le f(y)$ for all $x\le y$ and that $x>0$ implies $f(x)>0$.`: `and that` begins the next statement)
  if (List.range r.length).any fun i => (r[i]?).any (·.isIn [w!"and", w!"or", w!"but"]) && (r[i + 1]?).any (·.key == w!"that") && !has [w!"such"] (r.take i) then none
  if (clausesOf r).length != 1 || (cutClause r).isSome || (List.range r.length).any (fun i =>
    consequences.any fun p => p.length > 1 && starts p (r.drop i) && startsClause (dropComma (r.drop (i + p.length)))) then none
  some (q ++ r.map tidy ++ say (posOf r) ph!"," ++ dropCommaEnd a)

/-- `A for every NP` as a claim: the binder in front. -/
def trailingBinder (c : Ctx) (pre b : Items) : Step :=
  ((binderFirst c (some (c.avoid ++ lettersIn pre)) b).map fun r => [pre ++ r]).toList

/-- `If A for every NP, then B`: `If for every NP, A, then B`. The binder belongs to the condition alone,
so `B` does not speak of its letters. -/
def conditionBinder (c : Ctx) (pre b : Items) : Step := (do
  let (x, w, r) ← cutLast [ph!"if"] pre
  if (r.getLast?.map (·.key)) != some w!"then" then none
  let cond := dropCommaEnd r.dropLast
  if (clausesOf cond).length != 1 then none
  let cond' ← binderFirst c (some (c.avoid ++ lettersIn x)) cond
  let (_, _, q) ← (cutLast [ph!"for all", ph!"for every", ph!"for each", ph!"for any", ph!"for"] cond)
  if (newLetters c q).isEmpty || (newLetters c q).any (lettersIn b).contains then none
  some [x ++ say (posOf r) w ++ cond' ++ say (posOf b) ph!", then" ++ b] : Option (List Items)).toList

/-- `For every $n$ the number …`: the comma after a binder. Not behind its words: with a comma in front of the last `if` of `For every $x\in S$, $A$, and $B$ if $C$`
the condition would be one of both statements. -/
def binderComma (is : Items) : Step :=
  match is with
  | .wd f _ :: r =>
    if f != w!"for" then [] else
    let within (i : Nat) : Bool :=
      let q := (is.take i).drop 1
      -- (`For all $x>0$, $y>0$ we have …`, `For all $x>0$, $y>0$ if $x>y$ then …`: the phrase goes on behind its comma)
      let further : Bool := match frontEnd r with
        | some k => i > k + 1 && !((q.drop (k + 1)).all (fun x => x.isM || x.isIn [[44], w!"and"]) && (!(is[i]?).any (·.key == w!"if") ||
            (let c := (is.drop (i + 1)).takeWhile (·.key != w!"then"); i + 1 + c.length < is.length && !has [w!"if"] c)))
        | none => false
      !further && !(q.takeWhile fun x => !x.isIn [w!"such", w!"that", w!"which", w!"with", w!"satisfying", w!"whose", w!"for"]).any
        fun x => x.isIn verbWords || x.isIn [w!"we", w!"there", w!"it"]
    match (List.range is.length).find? fun i => i ≥ 2 && (is[i - 1]?).any (·.isM) && within i &&
        (is[i]?).any (·.isIn [w!"we", w!"one", w!"there", w!"the", w!"it", w!"if", w!"every", w!"each", w!"no", w!"both", w!"at", w!"exactly", w!"either"]) &&
        startsClause (is.drop i) with
    | some i => [[is.take i ++ say (posOf (is.drop i)) ph!"," ++ is.drop i]]
    | none => []
  | _ => []

/-- `For all $x,y\in A$, $x\ne y$, we have …`, `$φ$ for all $x\in A$, $x\ne0$.`: a formula after the comma that says something of the letters that
the quantifier phrase binds is a condition on them, `for all $x,y\in A$ with $x\ne y$`. Not the range of another letter (`for all $x>0$, $y>0$`), and
not the statement itself (`For all $x\in A$, $x>0$.`). -/
def apposedCondition (c : Ctx) (is : Items) : Step :=
  let links : List Codes := [w!"then", w!"that", w!"if", w!"iff", w!"and", w!"or", w!"but", w!"have", w!"so", w!"hence", w!"thus", w!"therefore", w!"implies",
    w!"whenever", w!"when", w!"unless", w!"where", w!"only", w!"such", w!"with", w!"satisfying"]
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := do
        let (q, _) ← ([(ph!"every", ph!"every"), (ph!"each", ph!"each")] ++ quantifiers).find? fun e => starts e.1 (i :: rest)
        let r := (i :: rest).drop q.length
        let ns := r.takeWhile (!·.isM)
        if ns.any fun x => match x with | .wd w _ => goesOn.contains w || verbWords.contains w | .ot t => t.tok != .punct 45 | _ => false then none
        let .mt b :: k :: .mt φ :: more := r.drop ns.length | none
        if k.key != [44] || !isStatement φ || !isStatement b then none
        let ls := introduces c b
        let known := ls ++ c.avoid ++ lettersIn acc
        if !(letters φ).any ls.contains || !(letters φ).all known.contains then none
        -- (what the phrase is about: a clause after it, or the statement before it)
        let front : Bool := match more with
          | k' :: r' => (k'.key == [44] && startsClause r' && !r'.head?.any (·.isM)) || (k'.isIn [w!"we", w!"there", w!"it"] && startsClause more)
          | [] => acc.head?.any fun x => match x with | .mt _ => true | .wd w _ => !links.contains w | _ => false
        if !front then none
        some (acc.reverse ++ (i :: rest).take (q.length + ns.length) ++ .mt b :: say k.pos ph!"with" ++ .mt φ :: more)
      match here with
      | some r => some r
      | none => go (i :: acc) rest
  (go [] is).toList.map ([·])
where
  quantifiers : List (List Codes × List Codes) := [(ph!"for all", ph!"for all"), (ph!"for every", ph!"for every"), (ph!"for each", ph!"for each"),
    (ph!"for any", ph!"for any"), (ph!"for some", ph!"for some"), (ph!"for", ph!"for all")]

/-- `there are $a$ and $b$ with $φ$, $ψ$ and $χ$`, `for all $x$ and $y$ such that $φ$, $ψ$, and $χ$ we have …`, `with $φ$, $ψ$, then …`: all of the conditions,
`with $(φ)\land(ψ)\land(χ)$`. The last formula of a phrase in front may be the statement (`For all $x$ with $x>0$, $x^2>0$.`): there the list has to end
before a comma or a clause. (Of `Let $a$ and $b$ be NP with $φ$, $ψ$ and $χ$.` see `objectCondition`.) -/
def conditionList (is : Items) : Step :=
  let p := posOf is
  let t (k : Tok) : PTok := ⟨k, p, true⟩
  let first := (after [ph!"then"] is).getD is
  if first.head?.any (·.isIn [w!"let", w!"fix", w!"consider"]) then [] else
  let front := first.head?.any (·.isIn [w!"for", w!"if", w!"when", w!"whenever", w!"given", w!"since", w!"as", w!"because", w!"every", w!"each", w!"any", w!"no"])
  -- (a relation; `$y\in B$` only about letters that stand before the list, otherwise it binds a new one)
  let fact (acc : Items) (ts : List PTok) : Bool := isStatement ts && !isSignature ts && (splitTop (· == .msym 44) (bodyOf ts)).isNone &&
    match splitTop isRelTok (bodyOf ts) with
    | some (l, r, _) => r.tok != .cmd w!"in" || ((singles (formulaOf 0 l)).getD []).all (lettersIn acc).contains
    | none => false
  -- (the formulas after the first one, and whether `and` stands before the last)
  let rec more (acc : Items) : Nat → Items → List (List PTok) → List (List PTok) × Bool × Items
    | 0, r, l => (l.reverse, false, r)
    | f + 1, r, l => match r with
      | .ot c :: .wd a _ :: .mt y :: r' => if c.tok == .punct 44 && a == w!"and" && fact acc y then ((y :: l).reverse, true, r') else (l.reverse, false, r)
      | .wd a _ :: .mt y :: r' => if a == w!"and" && fact acc y then ((y :: l).reverse, true, r') else (l.reverse, false, r)
      | .ot c :: .mt y :: r' => if c.tok == .punct 44 && fact acc y then more acc f r' (y :: l) else (l.reverse, false, r)
      | _ => (l.reverse, false, r)
  let clause (r : Items) : Bool := r.head?.any (·.isIn [w!"we", w!"there", w!"it", w!"one", w!"then"])
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := do
        let q ← [ph!"with", ph!"such that", ph!"satisfying"].find? fun q => starts q (i :: rest)
        let .mt x :: r := (i :: rest).drop q.length | none
        if !acc.any (·.isM) || !fact acc x then none
        let (ys, ended, r) := more acc (r.length + 1) r []
        if ys.isEmpty || (ended && ys.length < 2) then none
        let closed : Bool := match r with
          | [] => !front
          | k :: r' => if k.key == [44] then ended || clause r' else clause r || (ended && k.isIn ([[59], w!"such"] ++ verbWords))
        if !closed then none
        -- (`If $x>0$ for every $x\in A$ with $x>1$, $y>0$, then $B$.`: `$y>0$` is a condition of its own)
        let own := lettersIn (acc.takeWhile fun i => !i.isIn [[44], w!"for", w!"there", w!"every", w!"each", w!"any", w!"no", w!"all", w!"if"])
        if !ended && (acc.any fun i => i.isIn [w!"if"]) && !ys.all fun y => (letters y).any own.contains then none
        let all := (x :: ys).map fun y => [t (.msym 40)] ++ bodyOf y ++ [t (.msym 41)]
        some (acc.reverse ++ say p ph!"with" ++ [fm p (all.intersperse [t (.cmd w!"land")]).flatten] ++ r)
      match here with
      | some r => some r
      | none => go (i :: acc) rest
  (go [] is).toList.map ([·])

/-- The letters that stand alone on one side of a relation of a formula, or in a list there: `x` of `$x\ne0$` and of `$0<x<1$`, `x` and `y` of `$x<y$` and of
`$x,y>0$`; none of `$f(x)>0$`. -/
def aloneIn (ts : List PTok) : List Codes :=
  let rec sides : Nat → List PTok → List (List PTok)
    | f + 1, b => match splitTop isRelTok b with | some (l, _, r) => l :: sides f r | none => [b]
    | 0, b => [b]
  let b := bodyOf ts
  ((sides (b.length + 1) b).flatMap fun x => (listed (formulaOf 0 x)).getD []).eraseDups

/-- Whether a formula has the form of a condition on one of the letters `ls`: the letter stands alone on one side, the others do not name it, and nothing is a value or a
term with an index in `ls`. So are `$x\ne0$`, `$x<y$`, `$0<x<1$` and `$x\in B$`, and not `$f(x)>0$`, `$x<x^2$` or `$n\le a_n$`. -/
def bareOn (ls : List Codes) (ts : List PTok) : Bool :=
  let b := bodyOf ts
  let called : Bool := (b.zip (b.drop 1)).any fun (t, u) => u.tok == .msym 40 && (!(symKey t).isEmpty || t.tok == .rbrace || t.tok == .msym 39)
  let others : Bool := b.any fun t => [Tok.cmd w!"implies", .cmd w!"iff", .cmd w!"Rightarrow", .cmd w!"Leftrightarrow", .cmd w!"to", .cmd w!"mapsto", .cmd w!"coloneqq",
    .cmd w!"lor", .cmd w!"land", .cmd w!"vee", .cmd w!"wedge"].contains t.tok
  let own := (aloneIn ts).filter ls.contains
  !called && !others && !(subscriptLetters ts).any ls.contains && own.any fun v => (b.filter fun t => symKey t == v).length == 1

/-- The finding about a range whose chain begins with a letter in force, `for all $a<x$` and `Every real number $a<x$ satisfies …` after `Let $a$ be a positive real number.`, or has it in the middle,
`for all $x<a<y$`: the range may introduce this letter too, and what is known of it would be lost. With the finding the sentence that has the new letters in front, `for all $x$ with $a<x$`: only where
the two say the same (`Compile.olderDoubt`) the sentence is read. There is none for `for all integers $1\le a\le x$`, which is said of an `a` of its own. Not where the statement of the range does not name
`x`, which is a bound then (`$a_n>0$ for all $n\ge N$`), nor where a plural says what both letters of the statement are and the older one is of the running text. `same`: whether the words of the noun say of `a` all that is known of it. `standing`: the letters that hold in every later sentence of the result,
`ofText`: those of the running text; `known`: all letters in force; `valued`: the numbers with a value (`Let $a=5$.`). -/
def olderInRange (same : Codes → List Codes → Bool) (standing ofText known valued : List Codes) (toks : List PTok) : Option (Codes × Option (List PTok)) :=
  let body := sentenceBody toks
  let is := items body
  let quants : List Codes := [w!"all", w!"every", w!"each", w!"any", w!"some"]
  if (standing.isEmpty && ofText.isEmpty) || !has (w!"for" :: w!"given" :: quants) is then none else
  let heads := (phraseFormulas is).flatMap fun x => headLetters x.1
  let links : List Codes := [[44], w!"and", w!"or", w!"but", w!"then", w!"that", w!"so", w!"hence", w!"thus", w!"therefore", w!"where", w!"implies"]
  let conds : List Codes := [w!"if", w!"iff", w!"when", w!"whenever", w!"suppose", w!"assume", w!"let", w!"with", w!"such", w!"satisfying", w!"there"]
  let stops : List Codes := [w!"we", w!"there", w!"it", w!"then", w!"if", w!"with", w!"such", w!"that", w!"which", w!"satisfying", w!"where", w!"of", w!"in"] ++ verbWords
  let q (v : Codes) : Codes := w!"$" ++ v ++ w!"$"
  (List.range is.length).findSome? fun k => do
    let .mt ts ← is[k]? | none
    -- (the words since the last `for`, and the letters that a condition in front is about)
    let since := (is.take k).reverse.takeWhile (·.key != w!"for")
    -- (`for $a<x$ we have …`)
    let bare : Bool := since.isEmpty && k != 0
    let own : Nat := if since.length < k then 1 else 0
    -- (`Every real number $a<x$ satisfies …`, `Given a real number $a<x$, we have …`)
    let since := if since.length < k then since else match (is.take k).reverse.findIdx? (·.isIn (w!"given" :: quants)) with
      | some j => since.take (j + 1)
      | none => []
    if !bare && (since.isEmpty || !since.getLast?.any (·.isIn (w!"given" :: quants)) || since.any (·.isIn stops)) then none
    let noun := (since.takeWhile (!·.isIn quants)).filterMap fun i => match i with | .wd w _ => if w == w!"and" then none else some w | _ => none
    -- (`Given $a<x$, we have …`: a condition)
    if noun.isEmpty && since.getLast?.any (·.key == w!"given") then none
    -- (the statements of the range itself say nothing in front of it: `Suppose that $x\in A$ and $x>b$ for all $a<x$`)
    let before := is.take (k - since.length - own)
    let mine := if own == 0 then [] else
      before.reverse.takeWhile fun i => !i.isIn (conds ++ [w!"then", w!"that", w!"have", w!"has", w!"holds", w!"so", w!"hence", w!"thus", w!"therefore", w!"where"])
    let given := ((before.take (before.length - mine.length)).dropWhile (!·.isIn conds)).flatMap fun i => match i with | .mt φ => aloneIn φ | _ => []
    let enough (a : Codes) : Bool := same a noun && !given.contains a
    let new (v : Option (List Codes)) : Bool := v.any fun vs => vs.length == 1 && !vs.any fun v => known.contains v || [w!"\\pi", w!"\\infty", w!"e"].contains v
    let p := posOf (is.drop k)
    let inFront (news : List (List PTok)) : List PTok :=
      let more (r : Items) : List Codes × Items := (ph!"with", say p ph!"and" ++ r)
      let (link, rest) : List Codes × Items := match is.drop (k + 1) with
        | v :: w :: r => if v.key == w!"such" && w.key == w!"that" then (ph!"such that", say p ph!"and" ++ r) else if v.isIn [w!"with", w!"satisfying"] then more (w :: r) else (ph!"with", v :: w :: r)
        | r => (ph!"with", r)
      flat (is.take k ++ (if bare then say p ph!"all" else []) ++ ((news.map fun s => [Item.mt (formulaOf p s)]).intersperse (say p ph!"and")).flatten ++ say p link ++ [.mt ts] ++ rest) ++
        toks.drop body.length
    let sides := sidesOf ts
    let named := sides.map fun s => singles (formulaOf 0 s)
    let middle : Option (Codes × Option (List PTok)) := match named with
      | [x, some [a], y] =>
        if !(standing ++ ofText).contains a || !(new x || new y) || heads.contains a || enough a then none
        else if x.isNone && new y then some (a, none)
        else some (a, some (inFront ((sides.zip named).filterMap fun (s, v) => if new v then some s else none)))
      | _ => none
    if let some (a, again) := middle then
      return (w!"the range introduces " ++ q a ++ w!" anew, and what an earlier sentence says of " ++ q a ++ w!" would be lost: if the older " ++ q a ++
        w!" is meant, name the new letters in front (For all real numbers $x$ and $y$ with $x<a<y$ …), and use another letter if it is not", again)
    let (l, r, e) ← splitTop isRelTok (bodyOf ts)
    if !(isBound r.tok || [Tok.cmd w!"ne", .cmd w!"neq"].contains r.tok) then none
    let [a] ← singles (formulaOf 0 l) | none
    let vs ← singles (formulaOf 0 e)
    let x ← vs.head?
    -- (the statement of the range, in front of it or behind it)
    let front := ((is.take (k - since.length - 1)).reverse.takeWhile fun i => !i.isIn (links ++ conds)).filter (·.isM)
    let said := lettersIn (if front.isEmpty then is.drop (k + 1) else front)
    -- (`For all integers $n<m$ we have $m-n\ge1$.` after `Let $n$ be a positive integer.` in the running text: the plural says what both letters of the statement are)
    let pair : Bool := !standing.contains a && said.contains a && noun.head?.any [w!"integers", w!"numbers", w!"primes", w!"rationals", w!"naturals", w!"reals"].contains
    if !(standing ++ ofText).contains a || (bare && !valued.contains a) || !vs.any said.contains || enough a || pair then none
    if vs.any fun v => known.contains v || heads.contains v || given.contains v || [w!"\\pi", w!"\\infty", w!"e"].contains v then none
    -- (`for all $n<m$`: `for all $m>n$`)
    let turned : Tok := match r.tok with
      | .msym 60 => .msym 62
      | .msym 62 => .msym 60
      | .cmd n => .cmd ((([(w!"le", w!"ge"), (w!"leq", w!"geq"), (w!"leqslant", w!"geqslant")] : List (Codes × Codes)).findSome? fun (u, v) => if n == u then some v else if n == v then some u else none).getD n)
      | t => t
    -- (`$f(x)\le f(y)$ for all real numbers $x<y$`: the statement names both letters, and the range may introduce both)
    let both : Bool := !noun.isEmpty && (lettersIn mine).contains a
    let again := if bare || !noun.isEmpty then inFront [e] else flat (is.take k ++ [.mt (formulaOf p (e ++ [{ r with tok := turned }] ++ l))] ++ is.drop (k + 1)) ++ toks.drop body.length
    some (w!"the range introduces " ++ q a ++ w!" anew, for the letter in front is the one of the range, and what an earlier sentence says of " ++ q a ++ w!" would be lost: if the older " ++ q a ++
      w!" is meant, write the new letter in front (For all real numbers " ++ q x ++ w!" with …), and if both letters are new, say so (For all real numbers " ++ q a ++ w!" and " ++ q x ++ w!" with …)",
      if both then none else some again)

/-- `olderInRange` for every range of a sentence: the first finding, and the sentence with the new letters in front in all of them. -/
def olderRanges (same : Codes → List Codes → Bool) (standing ofText known valued : List Codes) : Nat → List PTok → Option (Codes × Option (List PTok))
  | 0, _ => none
  | f + 1, toks => (olderInRange same standing ofText known valued toks).map fun (msg, again) => (msg, again.bind fun ts =>
      match olderRanges same standing ofText known valued f ts with
      | some (_, again) => again
      | none => some ts)

/-- Whether a further statement stands behind `and`, `or` or a comma in the pieces: not a part of what the first one says of a letter that it binds, `there is
$y\in B$ with $y<x$ or $y>2x$`. -/
def severalClauses (known : List Codes) (is : Items) : Bool :=
  let joins : List Codes := [w!"and", w!"or", w!"but", w!"while", w!"whereas"]
  (List.range is.length).any fun i => i > 0 && (is[i]?).any (·.isIn ([44] :: joins)) && startsClause (is.take i) &&
    (let r := dropComma (is.drop i)
     let r := if r.head?.any (·.isIn joins) then r.drop 1 else r
     startsClause r && !(boundIn known (is.take i)).any (lettersIn (r.takeWhile (·.key != [44]))).contains)

/-- `For every $x\in\mathbb{R}$, $x\ne0$, we have $A$ if and only if $B$`, `for all $x,y\in A$, $x<y$, the number $x$ is …`: a formula between commas behind a range, about
its letters and in front of the statement, is a condition on them, `for every $x\in\mathbb{R}$ with $x\ne0$, we have …`, whatever stands behind. So is one that has
the form of such a condition in front of one formula, `For every $x\in\mathbb{R}$, $x\ne0$, $x^2>0$.`, or in front of the rest of the phrase, `for every $x\in A$, $x\ne0$, and
every $y\in B$, we have …`. Where a list of statements follows, the words do not say it: `For every $x\in A$, $x>0$, $f(x)>0$ and $g(x)>0$.` (`Compose.unclearApposed`), and
`For every $x$, $x<0$, $x=0$ or $x>0$.` is such a list. `known`: the letters in force. -/
def rangeConditions (known : List Codes) (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  if !has [w!"for"] is then toks else
  let stops : List Codes := [w!"we", w!"there", w!"it", w!"then", w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"so", w!"hence", w!"thus", w!"therefore",
    w!"but", w!"implies", w!"hold", w!"holds", w!"where", [58], [59]]
  let relative : List Codes := [w!"that", w!"which", w!"such", w!"with", w!"satisfying", w!"whose"]
  let links : List Codes := [w!"if", w!"iff", w!"whenever", w!"when", w!"unless", w!"provided", w!"only", w!"precisely", w!"exactly", w!"for", w!"so", w!"hence", w!"thus",
    w!"therefore", w!"with"]
  let inline (ts : List PTok) : Bool := ts.head?.any (·.tok == .mopen)
  let states (ts : List PTok) : Bool := inline ts && isStatement ts && !isSignature ts && !isAlso ts
  let sep (is : Items) : Option (Codes × List PTok × Items) := match is with
    | c :: .mt φ :: r => if c.isIn [[44], w!"and", w!"or"] then some (c.key, φ, r) else none
    | c :: w :: .mt φ :: r => if c.key == [44] && w.isIn [w!"and", w!"or"] then some (w.key, φ, r) else none
    | _ => none
  -- (`for every $x\in A$, $y\in B$, $x<y$, …`: the formulas that go on with the phrase)
  let rec phrase : Nat → List Codes → Items → Items → List Codes × Items × Items
    | f + 1, own, p, r => match r with
      | c :: .mt φ :: r' =>
        let new := (introduces { avoid := known ++ own } φ).filter (aloneIn φ).contains
        if c.key == [44] && !new.isEmpty && r'.head?.any (·.key == [44]) then phrase f (own ++ new) (p ++ [c, .mt φ]) r' else (own, p, r)
      | _ => (own, p, r)
    | 0, own, p, r => (own, p, r)
  let rec run : Nat → Items → List (Codes × List PTok) → List (Codes × List PTok) × Items
    | f + 1, r, l => match sep r with
      | some (w, φ, r') => if states φ then run f r' ((w, φ) :: l) else (l.reverse, r)
      | none => (l.reverse, r)
    | 0, r, l => (l.reverse, r)
  let quantWords : List Codes := [w!"all", w!"every", w!"each", w!"any"]
  -- (`and every $y\in B$, we have …`: a phrase without a verb)
  let further (is : Items) : Bool := match is with
    | a :: q :: r =>
      let p := r.takeWhile (·.key != [44])
      a.key == w!"and" && q.isIn quantWords && p.any (·.isM) && !p.any (·.isIn (stops ++ verbWords)) && startsClause (dropComma (r.drop p.length))
    | _ => false
  let here (i : Item) (rest : Items) : Option (Items × Items) := do
    if !(i.key == w!"for" || further (i :: rest)) then none
    let p := rest.takeWhile (·.key != [44])
    let quant : Bool := p.head?.any (·.isIn quantWords)
    let first ← p.findSome? fun x => match x with | .mt ts => some ts | _ => none
    if !(quant || p.length == 1) || p.any (·.isIn stops) || (p.takeWhile (!·.isIn relative)).any (·.isIn verbWords) || !inline first then none
    let own := if quant then (phraseNames (i :: p)).map (·.1) ++ (lettersIn (p.takeWhile (!·.isIn relative))).filter (!known.contains ·) else headLetters first
    let (own, p, r) := phrase (rest.length + 1) own p (rest.drop p.length)
    let (l, t) := run (r.length + 1) r []
    if l.isEmpty || !l.head?.any (·.1 == [44]) then none
    let names (φ : List PTok) : Bool := (letters φ).any own.contains
    -- (a clause behind the comma that is no formula)
    let t' := dropComma t
    let parted := t.head?.any (·.key == [44])
    let strong : Bool := startsClause t' && (t'.head?.any (·.isIn [w!"we", w!"it"]) || (t'.head?.any (·.key == w!"one") && (t'[1]?).any (·.isIn verbWords)) ||
      (parted && ((t'.head?.any (·.key == w!"if") && has [w!"then"] t') || (t'.head?.any (·.key == w!"for") && (t'[1]?).any (·.isIn quantWords)))))
    let clause : Bool := (parted || t'.head?.any (·.key == w!"there")) && startsClause t' && (match t'.head? with
      | some (.mt ts) => !isStatement ts
      | some w => w.isIn [w!"there", w!"one", w!"the", w!"every", w!"each", w!"no", w!"both", w!"either", w!"neither", w!"all", w!"exactly", w!"at", w!"a", w!"an", w!"some", w!"none"]
      | none => false) && !severalClauses known (t'.takeWhile (!·.isIn links))
    let (cs, t) ←
      if strong || clause || further t' then some (l, t)
      else match l.reverse with
        | (w, φ) :: more => if w == [44] && !more.isEmpty && more.all (fun x => bareOn own x.2) && (t.isEmpty || t'.head?.any (·.isIn links)) then
            some (more.reverse, say (posOf r) [[44]] ++ .mt φ :: t) else none
        | [] => none
    if cs.isEmpty || !cs.all fun x => names x.2 then none
    let ws := (cs.drop 1).map (·.1)
    let given := has relative p
    if ws.contains w!"or" && (given || ws.contains w!"and" || (ws.getLast?) != some w!"or") then none
    if given && has [w!"or"] p then none
    let pos := posOf r
    let word := say pos (if ws.contains w!"or" then ph!"or" else ph!"and")
    let c := (cs.map fun x => [Item.mt x.2]).intersperse word |>.flatten
    let link := if given then say pos ph!"and" else if cs.length == 1 then say pos ph!"with" else say pos ph!"such that"
    some (i :: p ++ link ++ c, t)
  let rec go : Nat → Items → Items → Items × Bool
    | f + 1, acc, i :: rest => match here i rest with
      | some (p, t) => ((go f (p.reverse ++ acc) t).1, true)
      | none => go f (i :: acc) rest
    | _, acc, is => (acc.reverse ++ is, false)
  let (out, changed) := go (is.length + 1) [] is
  if changed then flat out ++ toks.drop body.length else toks

/-- The finding about a list behind the first condition in front where the words do not show its end, `For all $x>0$, $f(x)>0$ and $g(x)>0$, $h(x)>0$.` -/
def unclearClosed : Codes :=
  w!"the words do not say where the conditions in front end and where the statement begins: write `then` in front of the statement (If $A$, $B$ and $C$, then $D$), or `we have` (For all $x$ with $A$, $B$ and $C$ we have $D$)"

/-- Words with which a statement, or what stands in front of it, begins behind other words. -/
def openingWords : List Codes := [[44], [58], [59], w!"that", w!"then", w!"have", w!"and", w!"but", w!"so", w!"hence", w!"thus", w!"therefore", w!"while", w!"whereas", w!"moreover",
  w!"also", w!"now", w!"get", w!"obtain", w!"suppose", w!"assume"]

/-- Words of a condition in front of its statement or behind it. -/
def conditionOpeners : List Codes := [w!"if", w!"when", w!"whenever", w!"since", w!"because", w!"as", w!"given", w!"provided", w!"assuming"]

/-- Whether the words `is` end with a statement, `$x>0$` or `$x$ is positive`, and not with a formula of a range (`for all $x>0$`). -/
def endsStated (is : Items) : Bool :=
  let tail := (is.reverse.takeWhile fun i => !i.isIn (openingWords ++ conditionOpeners ++ [w!"iff", w!"let", w!"with", w!"satisfying", w!"where", w!"for"])).reverse
  let opener := (is.take (is.length - tail.length)).getLast?
  !opener.any (·.isIn [w!"for", w!"let"]) && tail.any fun i => i.isIn verbWords || (match i with | .mt ts => isStatement ts && !isSignature ts | _ => false)

/-- Whether the last one of the words `ws` and `stops` in `is` is one of `ws`, and opens a phrase in front of a statement: `If $a>0$ and $b>0$`, `Then for all $a>0$`, and not `$a>0$ if $b>0$`. -/
def endsInFront (ws stops : List Codes) (is : Items) : Bool := match is.reverse.findIdx? (·.isIn (ws ++ stops)) with
  | some i =>
    let j := is.length - 1 - i
    -- (`for every` is one phrase)
    let k := if j > 0 && (is[j - 1]?).any (·.key == w!"for") then j - 1 else j
    (is[j]?).any (·.isIn ws) && (k == 0 || (is[k - 1]?).any (·.isIn openingWords))
  | none => false

/-- Whether a phrase that follows the words `is` stands behind a statement, `Then $xy>0$ for all …`, `We have $xy>0$, provided that …`, and not in front of one. -/
def behindStatement (is : Items) : Bool :=
  let a := dropCommaEnd is
  endsStated a && (a.length == is.length || !endsInFront (conditionOpeners ++ [w!"for", w!"let", w!"every", w!"each", w!"any"]) [w!"then", w!"we", w!"have", [44], [59]] a)

/-- The parts of a list of statements without words that join or bind (`$x>0$, $y$ is even and $z<1$`), the words that stand before each part but the first (a comma, `and`, `or`, or a
comma and one of them), and what stands behind the list. `closing`: whether this is the part behind `and`, where a link may follow, `$z<1$ if and only if …`. -/
def listedParts (closing : Bool := false) : Nat → Items → List Items × List (List Codes) × Items
  | 0, is => ([], [], is)
  | f + 1, is =>
    let links : List Codes := conditionOpeners ++ [w!"iff", w!"then", w!"so", w!"hence", w!"thus", w!"therefore", w!"but", w!"while", w!"whereas", w!"unless", w!"implies", w!"imply",
      w!"where", w!"which", w!"we", w!"let", w!"either", w!"neither", w!"both", w!"respectively", w!"there", w!"suppose", w!"assume", w!"for", w!"with", w!"such", w!"satisfying", w!"that",
      w!"namely", [58], [40], [41]]
    let x := is.takeWhile (!·.isIn ([[44], [59], w!"and", w!"or"] ++ if closing then [w!"if", w!"iff", w!"whenever", w!"provided", w!"only", w!"exactly", w!"precisely"] else []))
    let fact (i : Item) : Bool := match i with | .mt ts => isStatement ts && !isSignature ts | _ => false
    if !(startsClause x && x.any (fun i => i.isIn verbWords || fact i) && !has links x) then ([], [], is) else
    let r := is.drop x.length
    let sep : List Codes := match r with
      | c :: w :: _ => if c.key == [44] then (if w.isIn [w!"and", w!"or"] then [[44], w.key] else [[44]]) else if c.isIn [w!"and", w!"or"] then [c.key] else []
      | _ => []
    if sep.isEmpty then ([x], [], r) else
    match listedParts (sep.contains w!"and") f (r.drop sep.length) with
    | ([], _, _) => ([x], [], r)
    | (xs, seps, r') => (x :: xs, sep :: seps, r')

/-- Whether a part of a list is one formula with the form of a condition on a letter, `$x\ne1$`, `$0<x<1$` (`bareOn`). -/
def bareFact (x : Items) : Bool := match x with
  | [.mt ts] => bareOn (letters ts) ts
  | _ => false

/-- Whether a formula has the form of a range of its letters, `$x>0$`, `$y\in B$`, `$1\le i\le n$`. -/
def isRange (φ : List PTok) : Bool := isStatement φ && !isSignature φ && !isAlso φ && bareOn (headLetters φ) φ

/-- The ranges behind the first one in `for all $x>0$, $y>0$ and $z>0$` (`is`: the words behind the first formula), and what stands behind them. -/
def rangesInList : Nat → Items → List (List PTok) → List (List PTok) × Items
  | 0, r, l => (l.reverse, r)
  | f + 1, r, l => match r with
    | c :: .mt ψ :: r' =>
      -- (`$x>0$ and $y>0$ and $z>0$`)
      let another : Bool := match r' with | a :: .mt χ :: _ => a.key == w!"and" && isRange χ | _ => false
      if !isRange ψ then (l.reverse, r) else if c.key == [44] || (c.key == w!"and" && another) then rangesInList f r' (ψ :: l) else
      if c.key == w!"and" then ((ψ :: l).reverse, r') else (l.reverse, r)
    | c :: a :: .mt ψ :: r' => if c.key == [44] && a.key == w!"and" && !l.isEmpty && isRange ψ then ((ψ :: l).reverse, r') else (l.reverse, r)
    | _ => (l.reverse, r)

/-- `for all $x>0$, all $y>0$ and all $z>0$`: the ranges `φ` and `ψs` behind the words `w` (`for all`). -/
def eachRange (w : Items) (φ : List PTok) (ψs : List (List PTok)) : Items :=
  w ++ [.mt φ] ++ (List.range ψs.length).flatMap fun i => say (posOf w) (if i + 1 == ψs.length then ph!"and" else [[44]]) ++ w.drop 1 ++ [.mt (ψs.getD i [])]

/-- Whether letters have the same part in a formula: they stand beside each other in the alphabet (`x`, `y` and `z`, `a` and `b`; not `K`, `L`, `M` and `N`, the letters of constants), or they are one
letter with several indices. -/
def alphabetNeighbours (vs : List Codes) : Bool :=
  let bases := (vs.map letterBase).eraseDups
  (bases.zip (bases.drop 1)).all fun x => match x with
    | ([a], [b]) => (a + 1 == b || b + 1 == a) && ![a, b].any fun c => 75 ≤ c && c ≤ 78
    | _ => false

/-- The finding about a list behind the last condition of a sentence that may go on with the statement. -/
def unclearListAtEnd : Codes :=
  w!"the words do not say whether the list at the end goes on with the condition or with the statement: write `and` between conditions ($D$ if $A$ and $B$), put them in front (If $A$, $B$ and $C$, then $D$), or give a further statement a sentence of its own"

/-- `$xy\le\frac14$ for all real numbers $x$ and $y$ with $x>0$, $y>0$ and $x+y=1$.`, `$xy>0$ whenever $x>0$, $y>0$.`, `$xyz>0$ for all $x>0$, $y>0$ and $z>0$.`: the list behind the statement belongs
to the phrase that begins it. It is written with `and` for its commas, or with `all` in front of each range: the forms of the grammar take the phrase up to its first comma, and would claim the rest of the
list. Behind `for all $x$ with $A$` it is a list of conditions if each part names a letter of the range (none does in `$f(x)>0$ for all $x$ with $x>1$, $f(0)=0$ and $f(1)=1$`); behind `if` and in a
list with commas only, if each part is a bare condition on a letter. An error is the finding about the lists of which the words do not say it. A definition `called tame if $A$, $B$, $C$` takes
the whole list. `known`: the letters in force. -/
def listAtEnd (known : List Codes) (toks : List PTok) : Except Codes (List PTok) :=
  let body := sentenceBody toks
  let is := items body
  if (!has [[44]] is && (is.filter (·.key == w!"and")).length < 2) || !has (w!"for" :: w!"iff" :: w!"with" :: w!"such" :: w!"satisfying" :: conditionOpeners) is then .ok toks else
  let given := has [w!"suppose", w!"assume", w!"let"] (is.take 6)
  -- (the letter of `Let $x$ be a real number such that …`)
  let named : List Codes := match is with
    | w :: .mt φ :: _ => if w.key == w!"let" then headLetters φ else []
    | _ => []
  let defining := has [w!"called", w!"call", w!"say", w!"said", w!"define", w!"defined", w!"means"] is
  let ends : List (List Codes) := iffWords ++ [ph!"only if", ph!"if", ph!"whenever", ph!"provided that"]
  -- (`; moreover, …`, `, so …`, `, and $C$ if $D$`, and behind a list that `and` closes `if $D$`)
  let ended (closed : Bool) (r : Items) : Bool := match r with
    | [] => true
    | c :: r' => c.isIn [[58], [59]] || (closed && ends.any (starts · r)) ||
      (c.key == [44] && r'.head?.any fun w => !w.isM && !w.isIn [w!"the", w!"every", w!"each", w!"all", w!"both", w!"there", w!"it", w!"we", w!"one"])
  let joined (xs : List Items) : Items := match xs with
    | [] => []
    | x :: xs => x ++ xs.flatMap fun y => say (posOf y) ph!"and" ++ y
  -- (a condition in front whose statement has not begun: `If $xy>1$ for all $x$ with $A$, $B$ and $C$, $D$.`)
  let waits (before : Items) : Bool := endsInFront conditionOpeners [w!"then", [44], [59]] before
  -- (`Since $0<1$, we have $f(x)>0$ for all $x$ with $A$, …`: the statement has begun)
  let begun (q : Items) : Bool := has [w!"then"] q || (q.zip (q.drop 1)).any fun (c, w) => c.key == [44] && w.isIn [w!"we", w!"there", w!"it", w!"one"]
  let opened (before : Items) : Option Nat := (List.range before.length).find? fun i => (before[i]?).any (·.isIn conditionOpeners) && (i == 0 || (before[i - 1]?).any (·.isIn openingWords)) &&
    !begun (before.drop i)
  -- (where the range behind a statement begins at the end of these words, and the letters that it introduces)
  let rangeOf (before : Items) : Option (Nat × List Codes) := do
    let j ← (List.range before.length).reverse.find? fun j => (before[j]?).any (·.key == w!"for") && behindStatement (before.take j)
    let np := before.drop j
    -- (not `$A$ for all $x>1$, and for every integer $k$ with $B$ we have $C$`)
    if has ([[59], w!"iff", w!"then", w!"we", w!"with", w!"such", w!"satisfying"] ++ conditionOpeners ++ verbWords) np || (cut [ph!", and for", ph!", for", ph!", but for"] np).isSome then none
    let own := ((phraseNames np).map (·.1) ++ (lettersIn np).filter (!known.contains ·)).eraseDups
    if own.isEmpty then none else some (j, own)
  let fuel := is.length + 1
  let relative (before r : Items) : Option (Except Codes (Nat × Items)) := do
    let w ← ([ph!"such that", ph!"with", ph!"satisfying"] : List (List Codes)).find? (starts · r)
    let (j, own) ← rangeOf before
    let list := r.drop w.length
    let (xs, seps, rest) := listedParts false fuel list
    let names (x : Items) : Bool := (lettersIn x).any own.contains
    if xs.length < 2 || (waits before && rest.isEmpty) then none
    let commas := (seps.takeWhile (· == [[44]])).length
    -- (`with $A$ and $B$, $C$`)
    let front := opened before
    if commas == 0 then
      return ← (if (seps.drop 1).contains [[44]] && ended false rest && front.isNone && (xs.drop 2).any names then some (.error unclearListAtEnd) else none)
    let close := (seps[commas]?).getD []
    let many := if close.isEmpty then commas + 1 else commas + 2
    let mine := xs.take many
    let named := (mine.drop 1).map names
    if close.contains w!"or" || !named.any id then none
    let further := (seps[many - 1]?).getD []
    let last : Bool := many == xs.length
    let goesOn : Bool := further == [[44]] || further.contains w!"or" || (last && !ended (!close.isEmpty) rest)
    let clear : Bool := match front with
      | none => !goesOn && named.all id
      -- (a condition in front: `If $B$ and $xy>1$ for all $x$ with $A$, $B$ and $C$, $D$.`, `If $B$, then …`, and `If $B$, $xy>1$ for all $x$ with $A$, $B$ and $C$.` with one condition)
      | some i =>
        let single : Bool := let q := (before.take j).drop (i + 1); (q.filter (·.key == [44])).length == 1 && !has [w!"and", w!"or"] (q.dropWhile (·.key != [44]))
        named.all id && !further.contains w!"or" && (if close.isEmpty then last && !rest.isEmpty && ended false rest else !(last && rest.isEmpty) || single)
    if !clear then return ← if front.isSome then none else some (.error unclearListAtEnd)
    let behind := (List.range (xs.length - many)).flatMap fun i => let x := xs.getD (many + i) []; say (posOf x) (seps.getD (many - 1 + i) []) ++ x
    some (.ok (w.length, joined mine ++ behind ++ rest))
  let condition (before r : Items) : Option (Except Codes (Nat × Items)) := do
    let w ← (iffWords ++ [ph!"if", ph!"whenever", ph!"when", ph!"provided that", ph!"provided", ph!"as long as", ph!"given that", ph!"assuming that"]).find? (starts · r)
    if defining || (before.getLast?).any (·.isIn (openingWords.drop 1 ++ [w!"if", w!"iff", w!"only", w!"even", w!"not", w!"except", w!"exactly", w!"precisely", w!"just"])) || !before.any (fun i => i.isIn verbWords ||
      (match i with | .mt ts => isStatement ts | _ => false)) || ((before.getLast?).any (·.key == [44]) && !behindStatement before) then none
    let list := r.drop w.length
    let (xs, seps, rest) := listedParts false fuel list
    if xs.length < 2 || !seps.all (· == [[44]]) || !ended false rest || ((opened before).isSome && rest.isEmpty) then none
    -- (`$D$ if and only if $A$, $B$, and $f(x)>6$ for all $x\in S$`: `and` closes the list, whose last part is no bare condition. Not `$D$ if $A$, $B$, and $C$ if $E$`)
    let last : Items := match rest with
      | c :: w :: r' => if c.key == [44] && w.isIn [w!"and", w!"or"] then r' else []
      | _ => []
    if !last.isEmpty && (last.head?.any (·.isIn conditionOpeners) || !ends.any fun w' => (cut [w'] last).isSome) then none
    let first := xs.headD []
    let more := xs.drop 1
    -- (`Suppose that $f(x)=1$ if $x>0$, $f(0)=0$.`: a further assumption; `Suppose that $x^2>1$ if $x>1$, $x\ne2$.` about a letter in force may be either)
    let new := (lettersIn first).filter fun v => !known.contains v && !named.contains v
    if given && !more.any (fun x => (lettersIn x).any new.contains) then
      return ← if more.any fun x => (lettersIn x).any (lettersIn first).contains then some (.error unclearListAtEnd) else none
    let about : Bool := more.all fun x => bareFact x && (!given || (lettersIn x).any (lettersIn (before ++ first)).contains)
    some (if about then .ok (w.length, joined xs ++ rest) else .error unclearListAtEnd)
  let ranges (before r : Items) : Option (Except Codes (Nat × Items)) := do
    let w ← ([ph!"for all", ph!"for every", ph!"for each", ph!"for any"] : List (List Codes)).find? (starts · r)
    let .mt φ :: rest := r.drop w.length | none
    let (ψs, tail) := rangesInList fuel rest []
    -- (`for all $x>0$ and $y>0$ and $z>0$`)
    let ands : Bool := ψs.length > 1 && rest.head?.any (·.key == w!"and")
    if !isRange φ || ψs.isEmpty || !(ands || rest.head?.any (·.key == [44])) || !behindStatement before || (waits before && tail.isEmpty) then none
    -- (one range for each letter; a further formula about the same letter is a condition, `for all $x>0$, $x\ne1$`)
    let heads := (φ :: ψs).map headLetters
    if heads.flatten.eraseDups.length != heads.flatten.length then none
    let new : Bool := heads.flatten.all (!known.contains ·)
    let older : Bool := heads.flatten.all known.contains
    -- (`$a>0$ and $b>0$ and $c>0$`)
    let withAnd : Items := r.take w.length ++ [.mt φ] ++ ψs.flatMap fun ψ => say (posOf (r.take 1)) ph!"and" ++ [.mt ψ]
    -- (`for all $a>0$, $b>0$ and $c>0$ with $a+b+c=1$`)
    if tail.head?.any (·.isIn [w!"with", w!"such", w!"satisfying"]) then return ← if ψs.length > 1 && !ands && new then some (.ok (0, withAnd ++ tail)) else none
    if !ended true tail then none
    -- (`for all $x>0$, $y>0$` without `and`: ranges of the same form of neighbouring letters that the statement names; not `$a_n\le M$ for all $n\ge1$, $M>0$` or `$f(x)\le C$ for all $x>0$, $C>0$`)
    let closed : Bool := has [w!"and"] (rest.take (rest.length - tail.length))
    let signs := (φ :: ψs).map fun ts => ((bodyOf ts).filter (isRelTok ·.tok)).map (·.tok)
    let indexed := heads.map (·.all Math.indexLetters.contains)
    let alike : Bool := signs.all (some · == signs.head?) && indexed.all (some · == indexed.head?) && heads.flatten.all (lettersIn before).contains &&
      (closed || ands || alphabetNeighbours heads.flatten)
    -- (`Let $a,b\in\mathbb{R}$ with $ax\le b+y+z$ for all $x>0$, $y>0$ and $z>0$.`: the forms of the grammar take the third range for a further object of the `Let`)
    let formulaLet : Bool := ψs.length > 1 && (after [ph!"let"] before).any fun r => r.head?.any (·.isM) && !has [w!"be"] r
    if new && formulaLet && (closed || alike) then return .ok (0, eachRange (r.take w.length) φ ψs ++ tail)
    if new then return ← if !ands && (closed || alike) then some (.ok (0, withAnd ++ tail)) else none
    if older && (ands || alike) then some (.ok (0, eachRange (r.take w.length) φ ψs ++ tail)) else
    if (heads.drop 1).any (·.any known.contains) then some (.error unclearListAtEnd) else none
  let rec go : Nat → Items → Except Codes Items
    | 0, cur => .ok cur
    | k + 1, cur =>
      let (before, r) := (cur.take k, cur.drop k)
      match (relative before r).orElse fun _ => (condition before r).orElse fun _ => ranges before r with
      | some (.error msg) => .error msg
      | some (.ok (n, r')) => go k (before ++ r.take n ++ r')
      | none => go k cur
  match go is.length is with
  | .error msg => .error msg
  | .ok out => .ok (if out == is then toks else flat out ++ toks.drop body.length)

/-- `For all $x>0$, $y>0$ and $z>0$ we have $xyz>0$.`, `For all $x>0$, $y>0$ and $z>0$ with $x+y=z$, …`: each formula of the list introduces its letters, `for all $x>0$, all $y>0$ and all $z>0$`.
Behind a statement see `listAtEnd`, and in front of a formula `closedList`. `known`: the letters in force. -/
def rangeList (known : List Codes) (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  if !has [[44]] is || !has [w!"for"] is then toks else
  let clause : List Codes := [w!"we", w!"there", w!"it", w!"one"]
  let here (r : Items) : Option (Items × Items) := do
    let w ← ([ph!"for all", ph!"for every", ph!"for each", ph!"for any"] : List (List Codes)).find? (starts · r)
    let .mt φ :: rest := r.drop w.length | none
    let (ψs, tail) := rangesInList (is.length + 1) rest []
    if !isRange φ || ψs.isEmpty || !rest.head?.any (·.key == [44]) then none
    let goesOn : Bool := match tail with
      | i :: r' => i.isIn (clause ++ [w!"with", w!"such", w!"satisfying"]) || (i.key == [44] && r'.head?.any (·.isIn clause))
      | [] => false
    let heads := (φ :: ψs).flatMap headLetters
    if !goesOn || heads.eraseDups.length != heads.length || heads.any known.contains then none
    some (eachRange (r.take w.length) φ ψs, tail)
  let rec go : Nat → Items → Items → Items
    | 0, acc, r => acc.reverse ++ r
    | f + 1, acc, r => match r with
      | [] => acc.reverse
      | i :: rest => match here r with
        | some (x, tail) => go f (x.reverse ++ acc) tail
        | none => go f (i :: acc) rest
  let out := go (is.length + 1) [] is
  if out == is then toks else flat out ++ toks.drop body.length

/-- `Every real number $x$ with $x>0$, $x<1$ satisfies $x^2<1$.`, `No function $f$ such that $f(0)=0$ and $f(1)=1$ is constant.`: the verb belongs to the phrase that `every` or `no` begins, so that
each formula between them is a condition, `with $(x>0)\land(x<1)$`. (`with $A$ and $B$` is read as it stands.) -/
def subjectConditions (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  let heads : List Codes := [w!"every", w!"each", w!"any", w!"no", w!"all"]
  let fronts : List Codes := [w!"then", w!"that", w!"if", w!"hence", w!"thus", w!"therefore", w!"so", w!"and", w!"moreover", [44], [58]]
  let isVerb (i : Item) : Bool := i.isIn verbWords && !i.isIn [w!"holds", w!"hold"]
  if !has heads is || !has [w!"with", w!"such", w!"satisfying"] is then toks else
  let fact (ts : List PTok) : Bool := isStatement ts && !isSignature ts && (splitTop (· == .msym 44) (bodyOf ts)).isNone
  -- the formulas behind the first one, and what stands behind them
  let rec more : Nat → Items → List (List PTok) → List (List PTok) × Items
    | 0, r, l => (l.reverse, r)
    | f + 1, r, l => match r with
      | c :: .mt ψ :: r' =>
        if !fact ψ then (l.reverse, r) else if c.key == [44] then more f r' (ψ :: l) else if c.key == w!"and" then ((ψ :: l).reverse, r') else (l.reverse, r)
      | c :: a :: .mt ψ :: r' => if c.key == [44] && a.key == w!"and" && !l.isEmpty && fact ψ then ((ψ :: l).reverse, r') else (l.reverse, r)
      | _ => (l.reverse, r)
  let here (k : Nat) : Option Items := do
    let r := is.drop k
    if !r.head?.any (·.isIn heads) || !(k == 0 || (is[k - 1]?).any (·.isIn fronts)) then none
    let n ← (List.range r.length).find? fun j => [ph!"with", ph!"such that", ph!"satisfying"].any (starts · (r.drop j))
    let np := r.take n
    if !np.any (·.isM) || np.any (fun i => i.key == [44] || i.isIn verbWords) then none
    let such : Bool := starts ph!"such that" (r.drop n)
    let .mt φ :: rest := r.drop (if such then n + 2 else n + 1) | none
    let (ψs, tail) := more (is.length + 1) rest []
    if !fact φ || ψs.isEmpty || !(such || rest.head?.any (·.key == [44])) then none
    let tail ← match tail with
      | c :: v :: _ => if isVerb c then some tail else if c.key == [44] && isVerb v then some (tail.drop 1) else none
      | _ => none
    let p := posOf (r.drop n)
    let t (k : Tok) : PTok := ⟨k, p, true⟩
    let all := (φ :: ψs).map fun y => [t (.msym 40)] ++ bodyOf y ++ [t (.msym 41)]
    some (is.take k ++ np ++ say p ph!"with" ++ [fm p (all.intersperse [t (.cmd w!"land")]).flatten] ++ tail)
  match (List.range is.length).findSome? here with
  | some out => flat out ++ toks.drop body.length
  | none => toks

/-- `If $f$ is continuous, $f(0)<0$ and $f(1)>0$, $f(x)=0$ for some $x$.`, `For all real numbers $x$ and $y$ with $x>0$, $y>0$ and $x+y=1$, $xy\le1$.`: the word `and` closes the list of
conditions that the phrase in front begins, and the statement stands behind the next comma. The list is written with `and` for its commas (with `or` where `or` closes it), and a condition with
`then`: the forms of the grammar take the phrase up to its first comma, and would claim the rest of the list. An error is the finding about a list whose parts may be statements, and about
`If $A$, $B$, $C$.` In front of `we have` and `there is` the forms know the list. `known`: the letters in force. -/
def closedList (known : List Codes) (toks : List PTok) : Except Codes (List PTok) :=
  let body := sentenceBody toks
  let is := items body
  let ifs : List Codes := [w!"if", w!"when", w!"whenever"]
  let reasons : List Codes := [w!"since", w!"because"]
  if (is.filter (·.key == [44])).length < 2 || !has (ifs ++ reasons ++ [w!"for", w!"given", w!"provided"]) is then .ok toks else
  let joins : List Codes := [w!"and", w!"or"]
  let links : List Codes := [w!"if", w!"iff", w!"then", w!"so", w!"hence", w!"thus", w!"therefore", w!"but", w!"while", w!"whereas", w!"when", w!"whenever", w!"unless",
    w!"provided", w!"implies", w!"imply", w!"because", w!"since", w!"as", w!"where", w!"which", w!"we", w!"let", w!"either", w!"neither", w!"respectively", w!"there",
    w!"suppose", w!"assume", [58], [59], [40], [41]]
  let openers : List Codes := [[44], [58], [59], w!"that", w!"then", w!"have", w!"and", w!"but", w!"so", w!"hence", w!"thus", w!"therefore", w!"while", w!"whereas",
    w!"moreover", w!"also", w!"now", w!"get", w!"obtain"] ++ ifs
  let isFact (i : Item) : Bool := match i with | .mt ts => isStatement ts | _ => false
  -- (`$x$ or $y$ is positive`)
  let orSubject (x : Items) : Bool := match x with
    | .mt a :: w :: .mt b :: v :: _ => w.key == w!"or" && !isStatement a && !isStatement b && v.isIn verbWords
    | _ => false
  let plain (x : Items) : Bool := (startsClause x || orSubject x) && x.any (fun i => i.isIn verbWords || isFact i) && !has links x && !x.head?.any (·.key == w!"for") &&
    -- (`for every $x\in A$, $x\ne0$, and every $y\in B$, $y\ne0$, we have …`)
    !(x.head?.any (·.isIn [w!"every", w!"each", w!"all", w!"any", w!"some"]) && !has verbWords x)
  -- (`$y>0$ and $z>0$`: two parts of the list)
  let parted (x : Items) : Option (Items × Codes × Items) := (List.range x.length).findSome? fun k => match (x[k]? : Option Item) with
    | some w => if 0 < k && w.isIn joins && plain (x.take k) && plain (x.drop (k + 1)) then some (x.take k, w.key, x.drop (k + 1)) else none
    | none => none
  -- the other parts of the list, the word that closes it (none at the end of the sentence), and what stands behind the comma after it
  let rec more : Nat → Items → List Items → Option (List Items × Option Codes × Items)
    | 0, _, _ => none
    | f + 1, r, l =>
      let x := r.takeWhile (·.key != [44])
      let last : Bool := x.length == r.length
      let behind := r.drop (x.length + 1)
      match x with
      | [] => none
      | j :: y =>
        if j.isIn joins then (if !last && plain y then some ((y :: l).reverse, some j.key, behind) else none) else
        match parted x with
        | some (a, w, b) => if last then none else some ((b :: a :: l).reverse, some w, behind)
        | none => if !plain x then none else if last then some ((x :: l).reverse, none, []) else more f behind (x :: l)
  let ends : List (List Codes) := [ph!"we have", ph!"we also have", ph!"we get", ph!"we obtain", ph!"it holds", ph!"there is", ph!"there are", ph!"there exists", ph!"there exist", ph!"one has"]
  -- whether a statement stands here
  let states (d : Items) : Bool := match d with
    | [] => false
    | i :: r =>
      if ends.any (starts · d) || i.isIn [w!"so", w!"then"] then false
      -- (`For all $x>0$, $x\ne1$ and $y>0$, $y\ne1$, we have …`)
      else if ends.any (starts · ((d.dropWhile (·.key != [44])).drop 1)) then false
      else if i.isIn (w!"for" :: w!"given" :: ifs) then (i.key == w!"for" && (bareEnd r).isSome) || (let (p, b) := front 4 d; !p.isEmpty && startsClause b)
      else startsClause d || (i.isIn [w!"the", w!"a", w!"an", w!"both", w!"all"] && r.any fun x => x.isIn verbWords || isFact x)
  let here (before : Items) (w : Item) (r : Items) : Option (Except Codes (Items × Items)) := do
    -- (`Since $x>0$, $y>0$ and $x+y=1$, $xy\le1$.`)
    let reason : Bool := before.isEmpty && w.isIn reasons
    -- (`Provided that $x>0$, $y>0$ and $x+y=1$, $xy\le1$.`)
    let provided : Bool := w.key == w!"provided"
    let (w, r) : Item × Items := if !provided then (w, r) else (.wd w!"if" (W w.pos w!"if"), if r.head?.any (·.key == w!"that") then r.drop 1 else r)
    let cond : Bool := w.isIn ifs || reason
    if !(cond || w.isIn [w!"for", w!"given"]) || !(before.getLast?).all (·.isIn openers) || ((before.getLast?).any (·.key == [44]) && startsClause before.dropLast) then none
    let commas := (List.range r.length).filter fun j => (r[j]?).any (·.key == [44])
    -- what the phrase says before the comma at `j`: the condition, or what stands behind `with`
    let part (j : Nat) : Option Items :=
      let x := r.take j
      if cond then (if plain x then some x else none) else do
        let (np, _, y) ← cutLast suchWords x
        if plain y && !(List.range np.length).any (fun k => (np[k]?).any (·.key == [44]) && (np[k + 1]?).any isFact) then some y else none
    match commas.findSome? fun j => (part j).map fun y => (j, y) with
    | some (j, y) =>
      let (xs, word, d) ← more (r.length + 1) (r.drop (j + 1)) []
      match word with
      -- (`for all $x$ with $x>0$, $y>0$, $xy>0$`: conditions on the letters of the phrase, and the claim)
      | none => if xs.length ≥ 2 && !reason && (cond || !xs.dropLast.all fun x => match x with | [.mt ts] => bareOn (lettersIn (r.take j)) ts | _ => false) then some (.error unclearClosed) else none
      | some k =>
        if !states d then none
        -- (`Since $A$, $B$ or $C$, $D$.`: `$B$ or $C$` may be the reason with `$A$`, or what follows from it)
        if reason && k == w!"or" then return .error unclearClosed
        -- (`If $A$ and $f(x)>0$ for all $x$ with $x>0$, $x<1$, $B$.`: the range may go on behind its comma)
        let range := ((xs.getLast?).getD []).dropWhile (·.key != w!"for")
        let bound := if has suchWords.flatten range then ((phraseNames range).map (·.1)).filter (!known.contains ·) else []
        if d.head?.any fun x => match x with | .mt ts => (letters ts).any bound.contains | _ => false then return .error unclearClosed
        -- (`If $x=1$ or $x=2$, $y=1$ or $y=2$, …`: the commas do not say `or`)
        let mixed : Bool := (y :: xs).any fun x => (has [w!"or"] x || (k == w!"or" && has [w!"and"] x)) && (parted x).isSome
        if mixed && reason then none
        if mixed then return .error unclearClosed
        some (.ok (w :: r.take j ++ (xs.flatMap fun x => say (posOf x) [k] ++ x) ++ say (posOf d) (if cond && !reason then ph!", then" else ph!","), d))
    | none =>
      -- (`For all $x>0$, $y>0$ and $z>0$, $xyz>0$.`)
      if cond then none
      let j ← commas.head?
      let x := r.take j
      if !(x.getLast?).any isFact || has (verbWords ++ links) x || has suchWords.flatten x then none
      let (xs, word, d) ← more (r.length + 1) (r.drop (j + 1)) []
      -- (`For $x>0$, $y>0$, $xy>1$.`: no word says that `$y>0$` is a condition; `rangeConditions` reads `For all $x>0$, $x\ne1$, $f(x)>1$.`)
      let k ← match word with
        | some k => some k
        | none => if xs.length ≥ 2 && xs.dropLast.any bareFact && (rangeConditions known toks).map (·.tok) == toks.map (·.tok) then return .error unclearClosed else none
      if !states d then none
      let new (y : Items) : Bool := match y with
        | [.mt ts] => !(headLetters ts).isEmpty && (headLetters ts).all fun v => !known.contains v && !(lettersIn x).contains v
        | _ => false
      if k == w!"and" && xs.all new then some (.ok (w :: x ++ (xs.flatMap fun y => say (posOf y) [k] ++ y) ++ say (posOf d) ph!",", d))
      else some (.error unclearClosed)
  let rec go : Nat → Items → Items → Bool → Except Codes (Items × Bool)
    | 0, acc, r, changed => .ok (acc ++ r, changed)
    | f + 1, acc, r, changed => match r with
      | [] => .ok (acc, changed)
      | i :: rest => match here acc i rest with
        | some (.error msg) => .error msg
        | some (.ok (p, d)) => go f (acc ++ p) d true
        | none => go f (acc ++ [i]) rest changed
  match go (is.length + 1) [] is false with
  | .error msg => .error msg
  | .ok (out, changed) => .ok (if changed then flat out ++ toks.drop body.length else toks)

/-- `$a$ or $b$ is zero`, `either $n$ or $n+1$ is even`: `either $a$ is zero or $b$ is zero`. The words behind the verb are said of each of the terms, and the
whole is one statement beside other words (`$m$ or $n$ is even if and only if $mn$ is even`). Not where the words behind the verb do not end with the clause
(`$S$ or $T$ is closed and bounded`, `$f(x)$ or $g(x)$ is positive for every $x$`), and not with `not`. -/
def subjectsWithOr (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  if !has [w!"or"] is then toks else
  let term (i : Item) : Bool := match i with
    | .mt ts => ts.head?.any (·.tok == .mopen) && !isStatement ts && !(bodyOf ts).isEmpty && (splitTop (· == .msym 44) (bodyOf ts)).isNone
    | _ => false
  let verbs : List Codes := [w!"is", w!"has", w!"divides", w!"belongs", w!"lies", w!"contains"]
  let links : List Codes := [w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"where", w!"then", w!"only", w!"because", w!"since", w!"implies", w!"precisely", w!"exactly"]
  let joins : List Codes := [w!"and", w!"or", w!"but", w!"while", w!"whereas"]
  let blocked : List Codes := [w!"not", w!"neither", w!"nor", w!"for", w!"some", w!"every", w!"each", w!"all", w!"any", w!"no", w!"both", w!"either", w!"other", w!"one", w!"such",
    w!"which", w!"that", w!"whose", w!"with", w!"satisfying", w!"respectively", w!"it", w!"its", w!"they", w!"their", w!"we", w!"so", w!"hence"]
  let opens (prev : Option Item) : Bool := match prev with
    | none => true
    | some p => p.isIn ([[44], [58], [59], w!"that", w!"either", w!"have", w!"get", w!"obtain", w!"hence", w!"thus", w!"so", w!"therefore", w!"suppose", w!"assume", w!"moreover",
        w!"furthermore", w!"also"] ++ links ++ joins)
  let rec more : Nat → Items → List (Bool × Item) × Items
    | 0, r => ([], r)
    | f + 1, r =>
      let sep := r.takeWhile fun i => i.key == [44] || i.isIn [w!"or"]
      match r.drop sep.length with
      | x :: r' => if sep.isEmpty || !term x then ([], r) else let (l, t) := more f r'; ((has [w!"or"] sep, x) :: l, t)
      | [] => ([], r)
  let here (prev : Option Item) (i : Item) (rest : Items) : Option (Items × Items) := do
    if !term i || !opens prev then none
    let (l, r) := more (rest.length + 1) rest
    let v ← r.head?
    if !(l.getLast?).any (·.1) || !v.isIn verbs then none
    let p := (r.drop 1).takeWhile fun x => !x.isIn ([[44], [58], [59]] ++ links ++ joins)
    let after := r.drop (p.length + 1)
    if p.isEmpty || p.any (·.isIn blocked) || (after.head?.any (·.isIn joins) && !startsClause (after.drop 1)) then none
    let either : Items := if prev.any (·.isIn [w!"either"]) then [] else say i.pos ph!"either"
    some (either ++ i :: v :: p ++ l.flatMap fun (_, x) => say x.pos ph!"or" ++ x :: v :: p, after)
  let rec go : Nat → Items → Items → Items × Bool
    | f + 1, acc, i :: rest => match here acc.head? i rest with
      | some (p, t) => ((go f (p.reverse ++ acc) t).1, true)
      | none => go f (i :: acc) rest
    | _, acc, is => (acc.reverse ++ is, false)
  let (out, changed) := go (is.length + 1) [] is
  if changed then flat out ++ toks.drop body.length else toks

/-- `Then for every $x\in A$ the number $x+1$ is positive`, `… if and only if for every $x\in A$ every $y\in A$ satisfies $φ$`: the comma
after a quantifier phrase inside a sentence, where a clause begins right after a formula of the phrase. -/
def innerComma (is : Items) : Step := (do
  let k ← (List.range is.length).find? fun k => k ≥ 1 && (is[k]?).any (·.key == w!"for") && (is[k + 1]?).any (·.isIn [w!"every", w!"all", w!"each", w!"any"]) &&
    (is[k - 1]?).any (·.isIn [w!"then", w!"that", w!"if", w!"iff", w!"and", [44]])
  let r := is.drop k
  let i ← (List.range r.length).find? fun i => i ≥ 3 && (r[i - 1]?).any (·.isM) &&
    (r[i]?).any (·.isIn [w!"the", w!"every", w!"each", w!"no", w!"some", w!"both", w!"either", w!"exactly"]) && startsClause (r.drop i)
  if (r.take i).any (·.isIn ([[44], [59], w!"we", w!"there", w!"it"] ++ verbWords)) then none
  some [is.take k ++ r.take i ++ say (posOf (r.drop i)) ph!"," ++ r.drop i] : Option (List Items)).toList

/-- `Then for every $x\in A$, …`, `Then if $x>0$, then …` at the start of a sentence: `For every $x\in A$, …`, `If $x>0$, then …`. -/
def thenFor (is : Items) : Step := match is with
  | .wd w _ :: .wd f t :: r => if w == w!"then" && [w!"for", w!"if"].contains f then [[.wd f t :: r]] else []
  | _ => []

/-- The letters that a statement names, without those that it introduces itself: `there is an $x\in B$ with $x<0$` is about no `x` from before. -/
def outerLetters (q : Items) : List Codes :=
  let own := phraseLetters q
  (lettersIn q).filter (!own.contains ·)

/-- Whether the words `vp` said of the objects `ls` go on with a statement of its own that names none of them: after a comma and `and`, or after `and`
alone (`is positive and $n>3$`, `satisfies $x>0$ and $B$ is not empty`). In `satisfies $x>0$ and $n>3$` the verb has two objects. `joins`: the words
that join such a statement. -/
def standsApart (ls : List Codes) (vp : Items) (joins : List Codes := [w!"and", w!"but", w!"so"]) : Bool :=
  (List.range vp.length).any fun i =>
    let q := vp.drop (i + 1)
    let formulas : Bool := (vp[i - 1]?).any (·.isM) && (match q.head? with | some (.mt ts) => isStatement ts | _ => false)
    i ≥ 1 && (vp[i]?).any (·.isIn joins) && startsClause q && !formulas && !(outerLetters q).any ls.contains &&
      !has [w!"it", w!"its", w!"they", w!"their", w!"them"] q

/-- `Then for every $x\in A$, every $y\in A$ is positive`: `for every $x\in A$ and every $y\in A$, $y$ is positive`, where the second phrase
names its object. `some $y\in A$ satisfies $φ$` is `there is some $y\in A$ such that $φ$`, and `no $y\in A$ satisfies $φ$` is `there is no …`. -/
def innerQuantifier (c : Ctx) (pre b : Items) : Step :=
  let verb : Option Nat := b.findIdx? (·.isIn verbWords)
  match b, verb with
  | .wd q t0 :: _, some v =>
    let t := t0.pos
    let np := (b.take v).drop 1
    let r := b.drop v
    let ls := (newLetters { c with avoid := c.avoid ++ lettersIn pre } np)
    let plain : Bool := !np.isEmpty && !has [[44], [59], w!"and", w!"or", w!"that", w!"which", w!"such", w!"for"] np
    match ls with
    | [l] =>
      if !plain then [] else
      if (q == w!"some" || q == w!"no") && r.head?.any (·.key == w!"satisfies") then
        if standsApart ls r [w!"and", w!"but", w!"so", w!"or"] then [] else
        [[pre ++ say t (ph!"there is" ++ [q]) ++ np ++ say t ph!"such that" ++ r.drop 1]]
      else if (q == w!"every" || q == w!"each") && pre.getLast?.any (·.key == [44]) &&
          (cutLast [ph!"for every", ph!"for all", ph!"for each", ph!"for any"] pre).any (fun (_, _, p) => !has [w!"then"] p) then
        match Grammar.nameTok l with
        | some k => [[pre.dropLast ++ say t ph!"and every" ++ np ++ say t ph!"," ++ [fm t [⟨k, t, true⟩]] ++ r]]
        | none => []
      else []
    | _ => []
  | _, _ => []

/-- `Both $a$ and $b$ are even`: `$a$ and $b$ are even`. `$3$ divides both $a$ and $b$`: a statement for
each. -/
def bothStep (pre b : Items) : Step :=
  match b with
  | .wd w _ :: r =>
    if w != w!"both" then [] else
    let i := r.findIdx fun x => x.isIn [w!"are", w!"have"]
    if !eachAdjective (r.drop (i + 1)) || has [w!"both"] r then [] else [[pre ++ r]]
  | _ => (do
    let (a, _, r) ← cut [ph!"both"] b
    match a, r with
    | .mt s :: (v :: vs), .mt x :: .wd an _ :: .mt y :: tail =>
      if an != w!"and" || has [w!"and", w!"or", w!"not", [44]] a || !(v :: vs).all (fun i => !i.isM) || isStatement s then none
      if tail.any fun i => !(i.isIn [w!"if", w!"for", w!"when", w!"whenever"]) && tail.head? == some i then none
      let subj : Items := [.mt s]
      let p := posOf r
      if (cut [ph!"between", ph!"of", ph!"from"] a).isSome then none
      -- (one statement, where a condition or the second side of an equivalence follows)
      let mark : Items := if tail.head?.any (·.isIn [w!"if", w!"when", w!"whenever"]) then say p ph!"both" else []
      some [pre ++ mark ++ subj ++ (v :: vs) ++ [.mt x] ++ say p ph!"and" ++ subj ++ (v :: vs) ++ [.mt y] ++ tail]
    | _, _ => none : Option (List Items)).toList

/-- `$a+b$ and $ab$ are even`, `both $2a$ and $2b$ are even integers`: a statement about each of the terms, `$a+b$ is even` and `$ab$ is even`. -/
def eachTermStep (pre b : Items) : Step :=
  let b := match b with | .wd w t :: r => if w == w!"both" then r else .wd w t :: r | b => b
  let run := b.takeWhile fun i => i.isM || i.isIn [[44], w!"and"]
  let terms := run.filterMap fun i => match i with | .mt ts => some ts | _ => none
  -- (formulas joined by commas and `and`)
  let rec joined : Items → Bool
    | [.mt _] => true
    | .mt _ :: .ot t :: .wd w _ :: r => t.tok == .punct 44 && w == w!"and" && joined r
    | .mt _ :: i :: r => i.isIn [[44], w!"and"] && joined r
    | _ => false
  match b.drop run.length with
  | .wd v t :: p =>
    let p := (after [ph!"both", ph!"all"] p).getD p
    let ends : List Codes := [[59], w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"for", w!"implies", w!"imply", w!"such", w!"that",
      w!"where", w!"which", w!"so", w!"hence", w!"then", w!"but", w!"only"]
    if v != w!"are" || !joined run || terms.length < 2 || terms.length > 4 || terms.any isStatement || terms.all (fun ts => (single ts).isSome) ||
        !eachAdjective p || has verbWords p || has ends p || p.any (fun i => match i with | .mt ts => isStatement ts | _ => false) then [] else
    let each (q : Items) : List Items := terms.map fun ts => pre ++ [.mt ts] ++ say t.pos ph!"is" ++ q
    each p :: (singularNP p).toList.map each
  | _ => []

/-- The words after which a statement starts. -/
def subjectOpeners : List Codes := [[44], [59], w!"that", w!"if", w!"iff", w!"then", w!"when", w!"whenever", w!"unless", w!"provided", w!"implies",
  w!"suppose", w!"assume", w!"hence", w!"thus", w!"so", w!"therefore", w!"moreover", w!"furthermore", w!"also", w!"have", w!"since", w!"because",
  w!"but", w!"while", w!"whereas", w!"both", w!"either"]

/-- Whether the words before an `and` say something, `$c>1$`, `$n$ is even`, `$d$ divides $a$`, so that a statement can start after it. In
`exactly one of $a$ and $c$ is even`, `the sum of $a$ and $c$ is even` the `and` joins two formulas. -/
def endsStatement (before : Items) : Bool :=
  let before := dropCommaEnd before
  match before.getLast? with
  | some (.mt ts) => isStatement ts ||
    has verbWords (before.reverse.takeWhile fun i => !i.isIn (w!"and" :: w!"or" :: subjectOpeners))
  | some _ => true
  | none => false

/-- Whether a statement starts after the words `before`: at the beginning, after a comma, after `that`, `if`, `then`. `one`: also after `and`, `or`. -/
def opensSubject (one : Bool) (before : Items) : Bool := match before.getLast? with
  | none => true
  | some i => i.isIn subjectOpeners || (one && i.isIn [w!"and", w!"or"] && endsStatement before.dropLast)

/-- Whether a subject starts after the words `before`, those of the sentence up to a formula: `$d$` in `Suppose that $d$ divides $a$` and in `the
integer $d$ divides $a$`, not in `every divisor $d$ of $n$` or `the square of $d$ divides $a$`. After `and` one starts if the verb is of one object
(`one`): `$c>1$ and $d$ divides $a$`. -/
def subjectStarts (one : Bool) (before : Items) : Bool :=
  let opens := opensSubject one
  opens before ||
    -- (`the integer $d$`, `the real numbers $x$ and $y$`)
    [2, 3, 4].any fun k => match before.drop (before.length - k) with
      | t :: ns => before.length ≥ k && t.key == w!"the" && ns.all (fun x => match x with | .wd w _ => !goesOn.contains w && !verbWords.contains w | _ => false) &&
          opens (before.take (before.length - k))
      | [] => false

/-- `$d$ divides $a$ and $b$`, `$p$ divides $a$ or $b$`: a statement for each of the two numbers. Not where the
`and` joins another clause (`$c$ divides $a$ and $b$ is even`). -/
def dividesStep (is : Items) : Step :=
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := match i, rest with
        | .mt d, .wd v tv :: .mt a :: .wd j tj :: .mt b :: more =>
          if v == w!"divides" && (j == w!"and" || j == w!"or") && !isStatement d && !isStatement a && !isStatement b && subjectStarts true acc.reverse &&
              (more.isEmpty || more.head?.any (·.isIn [[44], [59], w!"if", w!"iff", w!"only", w!"unless", w!"then", w!"for", w!"when", w!"whenever",
                w!"but", w!"provided", w!"implies"]) || (more.head?.any (·.isIn [w!"and", w!"or"]) && startsClause (more.drop 1))) &&
              !(more.head?.any (·.key == [44]) && subjectGoesOn (more.length + 1) more) then
            -- (one statement, where another one stands beside it: `both $d$ divides $a$ and $d$ divides $b$ if and only if …`)
            let alone : Bool := !has [w!"and", w!"or", w!"if", w!"iff", w!"only", w!"unless", w!"when", w!"whenever", w!"implies", w!"provided"]
              (more ++ acc.takeWhile fun x => !x.isIn [w!"then", w!"that", [44]])
            -- (`the integer $d$ divides …`: first without the words)
            if !alone && !opensSubject true acc.reverse then none else
            some (acc.reverse ++ (if alone then [] else say tv.pos (if j == w!"and" then ph!"both" else ph!"either")) ++
              [.mt d, .wd v tv, .mt a, .wd j tj, .mt d, .wd v tv, .mt b] ++ more)
          else none
        | _, _ => none
      match here with
      | some r => some r
      | none => go (i :: acc) rest
  match go [] is with
  | some r => [[r]]
  | none => []

/-- `$a$ and $b$ are not both zero`: `$a\ne0$ or $b\ne0$`. `$a$ and $b$ are both even`: `$a$ and $b$ are even`. -/
def bothZeroStep (is : Items) : Step :=
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := match i, rest with
        | .mt a, .wd an _ :: .mt b :: .wd ar tr :: r =>
          if an != w!"and" || ar != w!"are" || isStatement a || isStatement b then none else
          match if subjectStarts false acc.reverse then after [ph!"not both zero", ph!"not both equal to zero"] r else none with
          | some more =>
            let p := posOf is
            let ne (x : List PTok) : Item := fm p (bodyOf x ++ [⟨.cmd w!"ne", p, true⟩, ⟨.mnum 0, p, true⟩])
            some (acc.reverse ++ (if more.isEmpty then [] else say p ph!"either") ++ [ne a] ++ say p ph!"or" ++ [ne b] ++ more)
          | none => match r with
            | .wd bo _ :: more =>
              let adj := more.takeWhile fun x => !x.isIn [[44], [59], w!"if", w!"then", w!"for", w!"when", w!"whenever", w!"and", w!"but"]
              if bo == w!"both" && eachAdjective adj then some (acc.reverse ++ [.mt a] ++ rest.take 2 ++ [.wd ar tr] ++ more) else none
            | _ => none
        | _, _ => none
      match here with
      | some r => some r
      | none => go (i :: acc) rest
  match go [] is with
  | some r => [[r]]
  | none => []

/-- `$f$ attains its maximum and its minimum on $[a,b]$`: a statement for each. `$f$ has a maximum [on $D$]`, of a function: it attains it. -/
def attainsStep (pre b : Items) : Step := (match b with
  | .mt f :: r => match after [ph!"has a maximum", ph!"has a minimum"] r with
    | some more => if isStatement f || !(more.isEmpty || more.head?.any (·.key == w!"on")) then [] else
        [[pre ++ [.mt f] ++ say (posOf r) ph!"attains its" ++ (r.drop 2).take 1 ++ more]]
    | none => []
  | _ => []) ++ (do
  let (s, v, r) ← cut [ph!"attains its", ph!"attains a", ph!"has a"] b
  let (x, _, r) ← cut [ph!"and its", ph!"and a", ph!"and"] r
  let ends : List Codes := [w!"maximum", w!"minimum", w!"supremum", w!"infimum"]
  match x, r with
  | [.wd m tm], .wd n tn :: rest =>
    if !ends.contains m || !ends.contains n || m == n || s.isEmpty then none
    let p := posOf r
    some [pre ++ s ++ say p v ++ [.wd m tm] ++ rest, pre ++ s ++ say p v ++ [.wd n tn] ++ rest]
  | _, _ => none : Option (List Items)).toList

/-- The phrase `np` of `$x$ is the only NP`, as it is said of every such object. Where its condition speaks of the object by the letter of the subject, `$x$ is
the unique real number with $x^3=2$`, the object has a letter of its own there: `every real number $y$ with $y^3=2$ is equal to $x$`. -/
def everySuch (c : Ctx) (pre : Items) (x : List PTok) (np : Items) : Option Items :=
  let mine := letters x
  if !(lettersIn np).any mine.contains then some np else
  match cut [ph!"such that", ph!"with", ph!"satisfying", ph!"for which"] np with
  | none => some np
  | some (n, w, r) =>
    let own : List Codes := (n.zip (n.drop 1)).flatMap fun (a, b) => match b with
      | .mt ts => if a.isIn Grammar.complementWords then [] else letters ts
      | _ => []
    if own.any mine.contains then none else
    if !own.isEmpty || !(lettersIn r).any mine.contains then some np else do
      let v ← single x
      let head := n.takeWhile fun i => !i.isM && !i.isIn Grammar.complementWords
      let marked : Bool := r.any fun i => match i with
        | .mt ts => (ts.zip (ts.drop 1)).any fun (t, u) => symKey t == v && (u.tok == .msym 95 || u.tok == .msym 39)
        | _ => false
      if head.isEmpty || (lettersIn n).contains v || marked then none
      let known := c.avoid ++ c.given ++ lettersIn pre ++ mine ++ lettersIn np
      let y ← [121, 122, 116, 115, 117, 119, 118].find? fun k => !known.contains [k]
      let p := posOf np
      some (head ++ [fm p [⟨.mvar y, p, true⟩]] ++ n.drop head.length ++ say p w ++ r.map fun i => match i with
        | .mt ts => .mt (ts.map fun t => if t.math && symKey t == v then { t with tok := .mvar y } else t)
        | i => i)

/-- `$2$ is the only even prime`: it is one, and every one is equal to it. -/
def onlyStep (c : Ctx) (pre b : Items) : Step := (do
  let (s, _, np) ← cut [ph!"is the only", ph!"is the unique"] b
  let s := (after [ph!"the number", ph!"the integer", ph!"the real number", ph!"the point", ph!"the element"] s).getD s
  match s with
  | [.mt x] =>
    if isStatement x || np.isEmpty || has (verbWords ++ [w!"and", w!"or", w!"if", w!"when", w!"up"]) np || has [[44]] np then none
    -- (`Suppose that $m$ is the only multiple of $3$ such that $m^2>10$.`: a description, where `m` stands for each multiple in the condition.
    -- Of an `m` in force, the condition gets a letter of its own, `everySuch`)
    let (noun, _, cond) := (cut [ph!"such that", ph!"so that", ph!"for which", ph!"with", ph!"satisfying", ph!"where", ph!"that", ph!"which"] np).getD (np, [], [])
    let name := single x <|> (match bodyOf x with | _ :: u :: _ => if u.tok == .msym 95 then (letters x).head? else none | _ => none)
    if has [w!"suppose", w!"assume"] pre && name.any (fun m => (lettersIn cond).contains m) && (ownLetter false noun).isNone then none
    let p := posOf np
    let h := (np.head?.map (·.key)).getD []
    let art : Codes := match h with | c :: _ => if [97, 101, 105, 111, 117].contains c && !(h.take 3 == w!"uni") then w!"an" else w!"a" | [] => w!"a"
    let all ← everySuch c pre x np
    -- (`$x$ is the only real number with $x^3=2$`: that `x` is a real number says nothing)
    let such ← match cut [ph!"such that", ph!"with", ph!"satisfying", ph!"for which"] np with
      | some (n, _, r) =>
        if n.map (·.key) != ph!"real number" then some ([.mt x] ++ say p [w!"is", art] ++ np) else
        if (letters x).isEmpty || !(lettersIn r).any (letters x).contains then none else some r
      | none => some ([.mt x] ++ say p [w!"is", art] ++ np)
    some [pre ++ such, pre ++ say p ph!"every" ++ all ++ say p ph!"is equal to" ++ [.mt x]]
  | _ => none : Option (List Items)).toList

/-- `(a) A; (b) B; and (c) C`: a statement for each label (`Grammar.inlineLabels`), behind the same front. The labels count from the first
one, and each begins after a comma, a semicolon or an `and`. -/
def enumStep (c : Ctx) (pre b : Items) : Step := (do
  let b := (after [ph!"the following hold :", ph!"the following holds :", ph!"the following statements hold :", ph!"the following assertions hold :",
    ph!"the following properties hold :", ph!"the following are true :", ph!"the following is true :", ph!"the following statements are true :",
    ph!"we have the following :", ph!"we have :", ph!"it holds :"] b).getD b
  let label (l : Codes) (is : Items) : Option Items := match is with
    | o :: .wd w _ :: c :: r => if o.key == [40] && w == l && c.key == [41] then some r else none
    | _ => none
  let any (is : Items) : Bool := Grammar.inlineLabels.any fun ls => ls.any fun l => (label l is).isSome
  let ls ← Grammar.inlineLabels.find? fun ls => ls.head?.any fun l => (label l b).isSome
  let trim (is : Items) : Items := dropCommaEnd (match is.reverse with
    | .wd w _ :: r => if w == w!"and" then r.reverse else is
    | _ => is)
  let rec go : Nat → List Codes → Items → Items → Option (List Items)
    | 0, _, _, _ => none
    | _ + 1, _, cur, [] => some [cur.reverse]
    | f + 1, ls, cur, i :: rest =>
      match ls.head?.bind (label · (i :: rest)) with
      | some r =>
        if !(cur.isEmpty || cur.head?.any (·.isIn [[44], [59], w!"and"])) then none
        else (go f (ls.drop 1) [] r).map (cur.reverse :: ·)
      | none => if any (i :: rest) then none else go f ls (i :: cur) rest
  let parts ← go (b.length + 1) ls [] b
  let parts := (parts.drop 1).map trim
  if parts.length < 2 || parts.any (·.isEmpty) then none
  -- (`Then (i) for every $x>1$ we have $x^2>1$; (ii) if $x<5$, then $x>0$.`: what a part introduces holds in that part alone, and as one of several
  -- statements of a sentence the second one would have `$x>1$` too. Not where it introduces the letter anew, or begins with the same condition)
  -- (of each letter: whether the part introduces it anew, whether it says nothing of it, `for all $x$`, and the formula)
  let about (is : Items) : List (Codes × Bool × Bool × List Tok) :=
    let phrases : List (Codes × Bool × Bool × List Tok) := (introducedIn is).flatMap fun (x : New) =>
      let ts : List PTok := match is[x.place]? with | some (.mt ts) => ts | _ => []
      let noun : List Codes := (((is.take x.place).reverse.takeWhile fun i => !i.isIn [w!"all", w!"every", w!"each", w!"any"]).map (·.key)).reverse
      let any : Bool := !x.cond && (single ts).isSome && [[], ph!"real number", ph!"real numbers"].contains noun &&
        (is[x.place + 1]?).all (·.isIn [[44], w!"we"])
      (newNames ts x.letters).map fun v => (v, !x.cond || x.noun, any, ts.map (·.tok))
    let ranges : List (Codes × Bool × Bool × List Tok) := (is.zip (is.drop 1)).flatMap fun (a, b) => match b with
      | .mt ts => if a.key == w!"for" then (headLetters ts).map fun v => (v, false, false, ts.map (·.tok)) else []
      | _ => []
    phrases ++ ranges
  -- (`(a) if $c>0$, …, and (b) if $c<0$, …`: two cases, and the second condition takes the place of the first one)
  let less : List Tok := [.msym 60, .cmd w!"le", .cmd w!"leq"]
  let more : List Tok := [.msym 62, .cmd w!"ge", .cmd w!"geq"]
  let cases (ts us : List Tok) : Bool := match (ts.zip us).filter fun (a, b) => a != b with
    | [(a, b)] => ts.length == us.length && ((less.contains a && more.contains b) || (more.contains a && less.contains b)) &&
        (a == .msym 60 || a == .msym 62 || b == .msym 60 || b == .msym 62)
    | _ => false
  let head (is : Items) : List (Codes × List Tok) := (is.takeWhile fun i => !i.isIn [[44], w!"then", w!"we"]).map fun i =>
    (i.key, match i with | .mt ts => ts.map (·.tok) | _ => [])
  let borrows (p q : Items) : Bool :=
    let names := lettersIn q ++ q.flatMap fun i => match i with | .mt ts => numbered ts | _ => []
    head p != head q && (about p).any fun (v, _, any, ts) => !any && !c.avoid.contains v && names.contains v &&
      !(about q).any fun (w, anew, _, us) => w == v && (anew || cases ts us)
  let rec anyBorrows : List Items → Bool
    | [] => false
    | p :: qs => qs.any (borrows p) || anyBorrows qs
  if anyBorrows parts then none
  some (parts.map (pre ++ ·)) : Option (List Items)).toList

/-- `The sequence $(1+\frac1n)^n$ converges to $e$`, written by its terms: `$\lim_{n\to\infty}(1+\frac1n)^n=e$`, where one
letter of the formula, its index, stands for nothing else. -/
def sequenceLimit (c : Ctx) (pre b : Items) : Step := (do
  let (s, _, r) ← cut [ph!"converges to", ph!"tends to"] b
  let s ← after [ph!"the sequence"] s
  let ([.mt e], .mt v :: more) := (s, r) | none
  if isStatement e || isStatement v || !(more.isEmpty) then none
  let known := c.avoid ++ lettersIn pre
  let [n] := (letters e).filter (!known.contains ·) | none
  let body := bodyOf e
  let i ← body.find? fun t => symKey t == n
  -- (`$(a_n)$`, `$a_n$`: the sequence by its name)
  if n.length != 1 || body.length ≤ 5 || (letters v).contains n then none
  let p := posOf b
  let t (k : Tok) : PTok := ⟨k, p, true⟩
  some [pre ++ say p ph!"we have" ++ [fm p ([t (.cmd w!"lim"), t (.msym 95), t .lbrace, i, t (.cmd w!"to"), t (.cmd w!"infty"), t .rbrace, t (.msym 40)] ++ body ++
    [t (.msym 41), t (.msym 61)] ++ bodyOf v)]] : Option (List Items)).toList

/-- `the number $x$` as `$x$`: the noun says what the formula is. A noun that says more (`the integer
$x$`) is stated as well: as what a noun says of a letter (`Grammar.nounMark`) where nothing introduces the letter before. -/
def appositionStep (c : Ctx) (pre b : Items) : Step :=
  match b with
  | .wd t _ :: r =>
    if t != w!"the" then [] else
    let ns := r.takeWhile fun i => match i with | .wd w _ => !goesOn.contains w && !verbWords.contains w | _ => false
    let rest := r.drop ns.length
    let words := ns.map (·.key)
    match rest with
    | .mt _ :: _ =>
      let i := rest.findIdx fun x => x.isIn verbWords
      let subj := rest.take i
      if subj.any (fun x => !(x.isM || x.isIn [[44], w!"and"])) || i == rest.length then [] else
      let known : List Codes := (c.avoid ++ c.given ++ phraseLetters pre).filter (!c.conds.contains ·)
      let names : List Codes := subj.flatMap fun x => match x with | .mt ts => (singles ts).getD [] | _ => []
      let mark : List Codes := if names.any (!known.contains ·) then [Grammar.nounMark] else []
      -- (a condition does not say that they are integers. An index letter is one without the noun)
      let unsaid : Bool := names.any fun v => c.conds.contains v && !([ph!"integer", ph!"integers"].contains words && Math.isIndexLetter v)
      if [ph!"number", ph!"numbers", ph!"value", ph!"values", ph!"quantity", ph!"quantities", ph!"expression", ph!"expressions"].contains words then [[pre ++ rest]]
      -- (a letter that nothing introduces is a real number: the noun says nothing)
      else if !mark.isEmpty && [ph!"real number", ph!"real numbers"].contains words then [[pre ++ rest]]
      else if unsaid then []
      else if [ph!"integer", ph!"real number", ph!"rational number", ph!"complex number", ph!"natural number"].contains words then
        [[pre ++ rest, pre ++ subj ++ say (posOf r) (ph!"is" ++ (if mark.isEmpty then [if words == ph!"integer" then w!"an" else w!"a"] else mark)) ++ ns]]
      else if [ph!"integers", ph!"real numbers", ph!"rational numbers", ph!"complex numbers"].contains words then
        [[pre ++ rest, pre ++ subj ++ say (posOf r) (ph!"are" ++ mark) ++ ns]]
      else []
    | _ => []
  | _ => []

/-- Letters for objects that a sentence names by a noun phrase only. -/
def fresh (c : Ctx) (is : Items) (n : Nat) : List PTok :=
  let used := c.avoid ++ lettersIn is
  ((([120, 121, 122, 117, 118, 119, 115, 116, 97, 98] : List Nat).filter fun x => !used.contains [x]).take n).map fun x => ⟨.mvar x, posOf is, true⟩

/-- Whether a formula has the shape that a noun names: `the product $ab$`, `the sum $a+b$`. -/
def hasShape (n : Codes) (ts : List PTok) : Bool :=
  let b := bodyOf ts
  let top := (withTop 0 b).filterMap fun (t, top) => if top then some t.tok else none
  let some' (l : List Tok) : Bool := l.any top.contains
  if b.isEmpty || isStatement ts || (mapName ts).isSome || top.contains (.msym 44) then false
  else if n == w!"sum" then some' [.msym 43, .cmd w!"sum"]
  else if n == w!"difference" then some' [.msym 45]
  else if n == w!"product" then !some' [.msym 43, .msym 45, .cmd w!"sum", .cmd w!"cup", .cmd w!"cap", .cmd w!"circ", .msym 47, .cmd w!"pm"] && b.length ≥ 2
  else if n == w!"quotient" || n == w!"ratio" || n == w!"fraction" then some' [.cmd w!"frac", .msym 47, .cmd w!"tfrac", .cmd w!"dfrac"] && !some' [.msym 43, .msym 45]
  else if n == w!"composition" || n == w!"composite" then some' [.cmd w!"circ"]
  else if n == w!"union" then some' [.cmd w!"cup", .cmd w!"bigcup"]
  else if n == w!"intersection" then some' [.cmd w!"cap", .cmd w!"bigcap"]
  else if n == w!"integral" then some' [.cmd w!"int"]
  else if n == w!"limit" then some' [.cmd w!"lim"]
  else if n == w!"factorial" then (b.getLast?).any (·.tok == .msym 33) && !some' [.msym 43, .msym 45, .cmd w!"cdot"]
  -- (`f'`, `f'(x)`)
  else if n == w!"derivative" then (match b with | _ :: q :: r => q.tok == .msym 39 && (r.isEmpty || r.head?.any (·.tok == .msym 40)) | _ => false)
  else false

/-- `hasShape` for a noun of two words: `the binomial coefficient $\binom nk$`, `the absolute value $|x|$`, `the square root $\sqrt x$`. -/
def hasShapeOf (a n : Codes) (ts : List PTok) : Bool :=
  let b := bodyOf ts
  let bar (t : PTok) : Bool := [Tok.msym 124, .cmd w!"lvert", .cmd w!"rvert"].contains t.tok
  if isStatement ts then false
  else if a == w!"binomial" && n == w!"coefficient" then match b with
    | t :: r => [Tok.cmd w!"binom", .cmd w!"dbinom", .cmd w!"tbinom"].contains t.tok && ((takeGroup r).bind fun g => takeGroup g.2).any (·.2.isEmpty)
    | [] => false
  else if a == w!"absolute" && n == w!"value" then b.length > 2 && b.head?.any bar && b.getLast?.any bar && (b.filter bar).length == 2
  else if a == w!"square" && n == w!"root" then match b with
    | t :: r => t.tok == .cmd w!"sqrt" && (takeGroup r).any (·.2.isEmpty)
    | [] => false
  else false

/-- What follows `the product $ab$`, without its arguments, `the product $ab$ of $a$ and $b$`, `the derivative $f'$ of $f$`, where they have the letters
of the formula. -/
def withoutArguments (ts : List PTok) (r : Items) : Items := match r with
  | .wd o _ :: r' =>
    let args := r'.takeWhile fun x => x.isM || x.isIn [[44], w!"and"]
    let args := (args.reverse.dropWhile (!·.isM)).reverse
    let own := lettersIn args
    if o == w!"of" && !args.isEmpty && own.all (letters ts).contains && (letters ts).all own.contains then r'.drop args.length else r
  | _ => r

/-- `the product $ab$` as `$ab$`, wherever it stands: the formula has the shape that the noun names. -/
def shapeStep (is : Items) : Step :=
  let rec go : Items → Items
    | .wd t t' :: .wd n n' :: .mt ts :: r =>
      if t == w!"the" && hasShape n ts then .mt ts :: go r else .wd t t' :: go (.wd n n' :: .mt ts :: r)
    | .wd t t' :: .wd a a' :: .wd n n' :: .mt ts :: r =>
      if t == w!"the" && hasShapeOf a n ts then .mt ts :: go r else .wd t t' :: go (.wd a a' :: .wd n n' :: .mt ts :: r)
    | i :: r => i :: go r
    | [] => []
  -- (the arguments of such a term)
  let rec bare : Nat → Items → Items
    | 0, is => is
    | f + 1, .wd t t' :: .wd n n' :: .mt ts :: r =>
      if t == w!"the" && hasShape n ts then .wd t t' :: .wd n n' :: .mt ts :: bare f (withoutArguments ts r) else .wd t t' :: bare f (.wd n n' :: .mt ts :: r)
    | f + 1, .wd t t' :: .wd a a' :: .wd n n' :: .mt ts :: r =>
      if t == w!"the" && hasShapeOf a n ts then .wd t t' :: .wd a a' :: .wd n n' :: .mt ts :: bare f (withoutArguments ts r)
      else .wd t t' :: bare f (.wd a a' :: .wd n n' :: .mt ts :: r)
    | f + 1, i :: r => i :: bare f r
    | _, [] => []
  let out := go (bare (is.length + 1) is)
  if out == is then [] else [[out]]

/-- `The sum of the series $S$ is $v$`, `The value of the integral $S$ equals $v$`: `$S=v$`. -/
def valueStep (pre b : Items) : Step := (do
  let nouns : List (List (List Codes) × List Codes) :=
    [([ph!"the sum of the series", ph!"the sum of the infinite series", ph!"the value of the series"], [w!"sum"]),
     ([ph!"the value of the integral", ph!"the integral"], [w!"int", w!"iint", w!"oint"]),
     ([ph!"the value of the sum", ph!"the sum"], [w!"sum"]), ([ph!"the value of the product", ph!"the product"], [w!"prod"]),
     ([ph!"the value of the limit", ph!"the limit"], [w!"lim"])]
  let (r, ops) ← nouns.findSome? fun (ps, ops) => (after ps b).map fun r => (r, ops)
  let (x, r) ← match r with | .mt x :: r => some (x, r) | _ => none
  let r ← after [ph!"is equal to", ph!"is", ph!"equals"] r
  let (v, r) ← match r with | .mt v :: r => some (v, r) | _ => none
  if isStatement x || isStatement v || !(bodyOf x).any (fun t => match t.tok with | .cmd n => ops.contains n | _ => false) then none
  if !(r.isEmpty || r.head?.any (·.isIn ([w!"for", w!"if", w!"whenever", w!"when", [44]]))) then none
  let p := posOf b
  some [pre ++ say p ph!"we have" ++ [fm p (bodyOf x ++ [⟨.msym 61, p, true⟩] ++ bodyOf v)] ++ r] : Option (List Items)).toList

/-- `$f$ vanishes identically on $D$`, `$f$ is identically zero on $D$`, `$f$ is zero on $D$`: `$f(x)=0$ for every $x\in D$`. So is
`$f$ is identically equal to $1$ on $D$`. -/
def identicallyStep (c : Ctx) (pre b : Items) : Step := (do
  let .mt f :: r0 := b | none
  let p := posOf b
  let t (k : Tok) : PTok := ⟨k, p, true⟩
  let zero := [ph!"vanishes identically on", ph!"vanishes everywhere on", ph!"vanishes on", ph!"is identically zero on", ph!"is zero on",
    ph!"is identically equal to zero on", ph!"is equal to zero on"]
  let (v, r) ← match after zero r0 with
    | some r => some ([t (.mnum 0)], r)
    | none => match after [ph!"is identically equal to", ph!"is identically", ph!"is equal to"] r0 with
      | some (.mt v :: .wd o _ :: r) => if o == w!"on" && !isStatement v then some (bodyOf v, r) else none
      | _ => none
  let .mt d :: more := r | none
  let h ← defHead (bodyOf f)
  if !h.args.isEmpty || isStatement d || !(more.isEmpty || more.head?.any (·.isIn [w!"if", w!"whenever", w!"when", [44]])) then none
  let [x] := fresh c (pre ++ b) 1 | none
  some [pre ++ say p ph!"we have" ++ [fm p (bodyOf f ++ [t (.msym 40), x, t (.msym 41), t (.msym 61)] ++ v)] ++
    say p ph!"for every" ++ [fm p ([x, t (.cmd w!"in")] ++ bodyOf d)] ++ more] : Option (List Items)).toList

/-- `There does not exist a NP …`: `There is no NP …` -/
def noneStep (pre b : Items) : Step :=
  let p := posOf b
  let one := after [ph!"there does not exist a", ph!"there does not exist an", ph!"there does not exist any", ph!"there exists no", ph!"there is not a", ph!"there is not any",
    ph!"there does not exist"] b
  let many := after [ph!"there do not exist any", ph!"there do not exist", ph!"there exist no", ph!"there are not any"] b
  match one, many with
  | some r, _ => [[pre ++ say p ph!"there is no" ++ r]]
  | _, some r => [[pre ++ say p ph!"there are no" ++ r]]
  | _, _ => []

def writtenWords : List (List Codes) := [ph!"can be written in the form", ph!"can be written as", ph!"can be expressed in the form",
  ph!"can be expressed as", ph!"can be represented as", ph!"can be represented in the form", ph!"is of the form", ph!"has the form",
  ph!"may be written as", ph!"may be written in the form"]

/-- `$n$ can be written as $a^2+b^2$ with integers $a$ and $b$`: `there exist integers $a$ and $b$ such that
$n=a^2+b^2$`. The subject may be a noun phrase: `every even integer`, `every integer $n\ge12$`; and the form
may name it again, `in the form $n=4a+5b$`. -/
def writtenStep (c : Ctx) (pre b : Items) : Step := (do
  let (s, _, r) ← cut writtenWords b
  let (e, r) ← match r with | .mt e :: r => some (e, r) | _ => none
  -- (the subject as the form names it, and the form)
  let (again, e) ← if !isStatement e then some (none, bodyOf e) else match splitTop isRelTok (bodyOf e) with
    | some (l, t, v) => if t.tok == .msym 61 && !hasTopRel v then some (some l, v) else none
    | none => none
  let r ← after [ph!"with", ph!"for some", ph!", where", ph!"where"] r
  let p := posOf r
  -- the objects: `integers $a$ and $b$`, `$a$ and $b$ are integers`, `$a,b\in\mathbb{Z}$`
  let ms := r.takeWhile fun x => x.isM || x.isIn [[44], w!"and"]
  let np := (after [ph!"are", ph!"is"] (r.drop ms.length)).getD (r.drop ms.length)
  if !ms.isEmpty && np.any (·.isM) then none
  let objs : Items := if ms.isEmpty then r else np ++ ms
  if has [w!"are", w!"is", w!"if"] objs || !objs.any (·.isM) then none
  -- (`some integer $k$`: `an integer $k$`)
  let nouns := objs.takeWhile (!·.isM)
  let plural := (nouns.getLast?).any fun x => (Grammar.DefForm.singular x.key).isSome
  let vowel := nouns.head?.any fun x => match x.key with | k :: _ => [97, 101, 105, 111].contains k | [] => false
  let bare := nouns.isEmpty || plural || nouns.head?.any (·.isIn [w!"a", w!"an"])
  let objs := if bare then objs else say p [if vowel then w!"an" else w!"a"] ++ objs
  let there := if plural then ph!"there exist" else ph!"there is"
  let eq (x : List PTok) : Item := fm p (x ++ [⟨.msym 61, p, true⟩] ++ e)
  let same (x : List PTok) : Bool := match again with | some l => l.map (·.tok) == x.map (·.tok) | none => true
  match s with
  | [.mt x] => if isStatement x || !same (bodyOf x) then none else some [pre ++ say p there ++ objs ++ say p ph!"such that" ++ [eq (bodyOf x)]]
  | .wd q _ :: np =>
    if ![w!"every", w!"each", w!"any", w!"all"].contains q || np.isEmpty then none
    match np.filterMap fun x => match x with | .mt ts => some ts | _ => none with
    | [] =>
      if again.isSome then none
      let [z] := fresh c (pre ++ b) 1 | none
      some [pre ++ say p ph!"for" ++ s ++ [fm p [z]] ++ say p ph!"," ++ say p there ++ objs ++ say p ph!"such that" ++ [eq [z]]]
    | [ts] =>
      -- (`every integer $n\ge12$`)
      let x := match splitTop isRelTok (bodyOf ts) with | some (l, _, _) => l | none => bodyOf ts
      if (introduces c ts).isEmpty || (relsOf ts).length > 1 || !same x then none
      some [pre ++ say p ph!"for" ++ s ++ say p ph!"," ++ say p there ++ objs ++ say p ph!"such that" ++ [eq x]]
    | _ => none
  | _ => none : Option (List Items)).toList

/-- The letters that the formulas of `is` give to objects, whether in force or not: `m` and `n` in `let $m$ and $n$ be integers`, `x` in `every real number $x$ greater than
$a$`, none in `a group of order $p^n$`. -/
def objectLetters (is : Items) : List Codes :=
  let measures : List Codes := [w!"order", w!"degree", w!"dimension", w!"rank", w!"size", w!"cardinality", w!"index", w!"length", w!"exponent", w!"characteristic"]
  (is.foldl (fun (acc : Bool × List Codes) i => match i with
    | .mt ts => (acc.1, if acc.1 then acc.2 else acc.2 ++ headLetters ts)
    | .wd .. => (if i.key == w!"and" then acc.1 else ![w!"that", w!"for", w!"let"].contains i.key &&
        (Grammar.objectWord i.key || usingWords.contains i.key || measures.contains i.key), acc.2)
    | .ot _ => (acc.1 && i.key == [44], acc.2)) (false, [])).2.eraseDups

/-- `S, where $x>y$` with a condition on letters that `S` itself introduces: the condition belongs to the words that introduce them. `Let $m$ and $n$ be integers, where $n\ne0$.` is
`Let $m$ and $n$ be integers. Suppose that $n\ne0$.`; `for all real numbers $x$ and $y$, where $x>y$, we have …` is `for all real numbers $x$ and $y$ with $x>y$, we have …`, and
`there is an integer $k$, where $k>5$` is `there is an integer $k$ with $k>5$`. A condition on other letters stays for the sentence (`Let $x\in[0,L]$, where $L>0$.`). -/
def ownWhereStep (is : Items) : Step := (do
  let (s, _, r) ← cut [ph!", where"] is
  if s.isEmpty || r.isEmpty || has [w!"called", w!"said", w!"say", w!"call"] s then none
  let p := posOf r
  -- (`S` without `Then`, `Moreover,` and the like in front)
  let opened (x : Items) : Items := x.dropWhile fun i => [[44], w!"then", w!"now", w!"next", w!"finally"].contains i.key
  let own := opened (match (ph!"in particular" :: joins).find? (starts · (opened s)) with | some j => (opened s).drop j.length | none => opened s)
  let first (ws : List Codes) : Bool := own.head?.any (·.isIn ws)
  -- the condition, up to the first comma behind which the sentence goes on
  let upTo (goes : Items → Bool) : Option (Items × Items) :=
    ((List.range r.length).find? fun i => (r[i]?).any (·.key == [44]) && goes (r.drop (i + 1))).map fun i => (r.take i, r.drop (i + 1))
  let names (cond : Items) (vs : List Codes) : Bool := startsClause cond && (lettersIn cond).any vs.contains &&
    !has ([w!"if", w!"or", w!"such", w!"when", w!"whenever", w!"unless", w!"provided", w!"where", w!"then", w!"let"] ++ binderWords) cond
  let joined (phrase cond : Items) : Items :=
    if has [w!"with", w!"such", w!"satisfying"] phrase then say p ph!"and" ++ cond else match cond with
      | [.mt _] => say p ph!"with" ++ cond
      | _ => say p ph!"such that" ++ cond
  -- (the last phrase of `S`)
  let last := (List.range s.length).reverse.find? fun i => (s[i]?).any (·.isIn [w!"for", w!"there"])
  let phrase := match last with | some i => s.drop i | none => []
  -- (those of its own words, not the ones of a condition behind them)
  let vs := objectLetters (phrase.takeWhile fun i => !i.isIn [w!"such", w!"with", w!"satisfying", w!"where"])
  if (lettersIn r).any vs.contains then
    let others := (objectLetters s).filter (!vs.contains ·)
    if own.length == phrase.length && phrase.head?.any (·.isIn [w!"for"]) then
      let (cond, rest) ← (upTo fun x => x.head?.any (·.isIn [w!"then", w!"we", w!"one", w!"there", w!"it"])).orElse fun _ => upTo startsClause
      if !names cond vs || !startsClause (match rest with | .wd w _ :: rest' => if w == w!"then" then rest' else rest | _ => rest) then none
      return [s ++ joined phrase cond ++ say p ph!"," ++ rest]
    else
      if first [w!"if", w!"when", w!"whenever"] || !names r vs || (lettersIn r).any others.contains then none
      return [s ++ joined phrase r]
  else
  let vs := objectLetters own
  -- (`Let $f\colon\mathbb{R}\to\mathbb{R}$, where $f(x)=x^2$.`: the formula defines the function, and is no condition)
  let defines (cond : Items) : Bool := match cond with
    | [.mt ts] => (match splitTop isRelTok (bodyOf ts) with
      | some (f :: p :: _, s, _) => s.tok == .msym 61 && p.tok == .msym 40 && (letters [f]).any vs.contains
      | _ => false)
    | _ => false
  if first [w!"let", w!"suppose", w!"assume", w!"fix", w!"take", w!"choose"] then
    let (cond, rest) := (upTo fun x => starts ph!"and let" x || starts ph!"let" x).getD (r, [])
    if !names cond vs || defines cond then none
    let rest := match rest with | .wd w _ :: rest' => if w == w!"and" then rest' else rest | _ => rest
    return [s, say p ph!"suppose that" ++ cond] ++ (if rest.isEmpty then [] else [rest])
  else if first [w!"if", w!"when", w!"whenever"] then
    let (cond, rest) ← upTo fun x => x.head?.any (·.isIn [w!"then"])
    if !names cond vs then none
    return [s ++ say p ph!"and" ++ cond ++ say p ph!"," ++ rest]
  else if first [w!"every", w!"each", w!"any", w!"a", w!"an", w!"no", w!"some"] && !has verbWords own then
    let (cond, rest) ← upTo fun x => x.head?.any (·.isIn (w!"satisfies" :: w!"satisfy" :: verbWords))
    if !names cond vs then none
    return [s ++ joined own cond ++ rest]
  else none : Option (List Items)).toList

def orderSign (t : Tok) : Bool := isLe t || isGe t || t == .msym 60 || t == .msym 62

/-- The letters that a formula of a phrase or of a where-clause introduces: `n` of `$n>2$`, `x` and `y` of `$x,y\in A$`, `a` of `$a<b$`. -/
def namedOf (ts : List PTok) : List Codes := match headLetters ts with
  | [] => letters (formulaOf 0 ((bodyOf ts).takeWhile (!isRelTok ·.tok)))
  | ls => ls

/-- The letters that the where-clause at the end of a sentence introduces (`Grammar.whereBinder`), also at the end of a `Let` sentence. The second list: the other letters of the bounds in
a clause in the plural, `b` of `where $a<b$ are real numbers`, which it introduces too if they are new. (In `where $k>n$ is an integer` it is `k` alone.) -/
def whereNames (toks : List PTok) : List Codes × List Codes := match Grammar.whereBinder toks with
  | some (letP, _) =>
    let subject := (letP.drop 1).takeWhile fun t => Grammar.textWord t != some w!"be"
    let one : Bool := (letP.drop (subject.length + 2)).head?.any fun t => (Grammar.textWord t).any [w!"a", w!"an"].contains
    let formulas : List (List PTok) := (items subject).filterMap fun x => match x with | .mt ts => some ts | _ => none
    let heads := (formulas.flatMap namedOf).eraseDups
    let bounds := if one then [] else formulas.filter fun ts => hasTopRel (bodyOf ts) && (relsOf ts).all orderSign
    (heads, ((bounds.flatMap letters).eraseDups).filter (!heads.contains ·))
  | none => ([], [])

/-- `Let $f\colon[a,b]\to\mathbb{R}$ be a function with $f(a)=0$, where $a<b$ are real numbers.`: first `Let $a<b$ be real numbers.`, and then the sentence without its where-clause
(`Grammar.whereBinder`). Not where a letter of the clause is in force, nor where the sentence introduces it itself (`ownWhereStep`). -/
def whereFirst (c : Ctx) (toks : List PTok) : Step := (do
  let is := items (sentenceBody toks)
  if !is.head?.any (·.isIn [w!"let", w!"suppose", w!"assume"]) then none
  let (letP, main) ← Grammar.whereBinder toks
  let main := items (sentenceBody main)
  -- (`Let $m$ and $n$ be integers`, `and let $x$ be …`)
  let own : List Codes := (main.foldl (fun (acc : Bool × List Codes) i => match i with
    | .mt ts => (acc.1, if acc.1 then acc.2 ++ headLetters ts ++ (singles ts).getD [] else acc.2)
    | _ => (i.key == w!"let" || (acc.1 && i.isIn [[44], w!"and"]), acc.2)) (false, [])).2 ++ phraseLetters main
  let (heads, more) := whereNames toks
  if heads.isEmpty || heads.any (fun v => c.avoid.contains v || c.given.contains v) || (heads ++ more).any own.contains then none
  some [items (sentenceBody letP), main] : Option (List Items)).toList

/-- Whether a sentence introduces at its end a letter that one in front of it names: `Let $f\colon[0,T]\to\mathbb{R}$ be a function.` and `Suppose that $f(0)=0$, where $T>0$ is a real
number.` The letters of a where-clause come first, for all that the sentence says. -/
def whereLate (v : List (List PTok)) : Bool :=
  (v.foldl (fun (acc : Bool × List Codes) p => (acc.1 || ((whereNames p).1 ++ (whereNames p).2).any acc.2.contains, acc.2 ++ lettersIn (items p))) (false, [])).1

/-- `S, where $n\ge2$, VP`: the condition first. -/
def whereStep (c : Ctx) (pre b : Items) : Step := (do
  let (s, _, r) ← cut [ph!", where", ph!", with"] b
  let i ← (List.range r.length).find? fun i => (r[i]?).any (·.key == [44]) && (r[i + 1]?).any (·.isIn verbWords)
  let cond := r.take i
  let vp := r.drop (i + 1)
  if s.isEmpty || !startsClause cond || has ([w!"if", w!"or"] ++ binderWords) cond then none
  -- (`an integer $n$, where $n>2$, …`: the condition belongs to the phrase, `ownWhereStep`)
  let own := phraseLetters s ++ (if s.head?.any (·.isIn [w!"a", w!"an"]) then objectLetters s else [])
  if (lettersIn cond).any own.contains then none
  let bound := (lettersIn cond).filter (!(c.avoid ++ lettersIn pre).contains ·)
  if bound.isEmpty then (addCond pre cond).map fun p => [p ++ s ++ vp]
  else if pre.isEmpty then some [say (posOf cond) ph!"suppose that" ++ cond, s ++ vp] else none : Option (List Items)).toList

/-- `The equation $E$ has exactly two real solutions [in $D$]`: `There are exactly two real numbers $x$
such that $E$`. Only solutions are counted so: a number of roots may count multiplicities. The
unknown is the one letter of the equation that nothing binds. -/
def solutionsStep (c : Ctx) (pre b : Items) : Step := (do
  let r ← after [ph!"the equation"] b
  let (e, r) ← match r with | .mt e :: r => some (e, r) | _ => none
  let r ← after [ph!"has", ph!"admits", ph!"possesses"] r
  let quant := if (after [ph!"exactly", ph!"precisely"] r).isSome then r.take 1 else r.take 2
  if !([ph!"exactly", ph!"precisely", ph!"at most", ph!"at least"].contains (quant.map (·.key))) then none
  let k ← (r.drop quant.length).head?
  if !k.isIn Grammar.smallNumbers then none
  let r := r.drop (quant.length + 1)
  let kind := r.takeWhile fun x => !x.isIn [w!"solution", w!"solutions"]
  let s ← (r.drop kind.length).head?
  let one := s.key == w!"solution"
  let noun ← match kind.map (·.key) with
    | [] => some []
    | ks =>
      if ks.getLast? == some w!"real" && ks.all [w!"real", w!"positive", w!"negative", w!"nonnegative", w!"distinct", w!"different"].contains then
        some ((ks.filter fun k => ![w!"distinct", w!"different"].contains k) ++ [if one then w!"number" else w!"numbers"])
      else if ks == ph!"integer" || ks == ph!"positive integer" then some (ks.dropLast ++ [if one then w!"integer" else w!"integers"]) else none
  let rest := r.drop (kind.length + 1)
  let (dom, more) ← match rest with
    | .wd i _ :: .mt d :: more => if i == w!"in" && !isStatement d then some (some d, more) else some (none, rest)
    | _ => some (none, rest)
  if noun.isEmpty == dom.isNone then none
  let p := posOf b
  let bound := c.avoid ++ lettersIn pre
  let [x] := unknowns bound [] (bodyOf e) | none
  if !(more.isEmpty || more.head?.any (·.isIn [w!"if", w!"when", w!"for", w!"whenever"])) || (lettersIn more).contains (symKey ⟨x, p, true⟩) || relsOf e != [.msym 61] then none
  let t (k : Tok) : PTok := ⟨k, p, true⟩
  let obj := fm p ([t x] ++ match dom with | some d => t (.cmd w!"in") :: bodyOf d | none => [])
  some [pre ++ say p (if one then ph!"there is" else ph!"there are") ++ quant ++ [k] ++ say p noun ++ [obj] ++ say p ph!"such that" ++ [tidy (.mt e)] ++ more] :
  Option (List Items)).toList

/-! ### Objects that a sentence introduces -/

/-- What an adjective alone says of the letters `vs`: `Let $n$ be odd` is about an odd integer. `positive`
is said of integers and of real numbers, so it is not here. (Not of a letter that numbers do not have, `numberLetter`: `Let $f$ be odd.` may be about a
function, `Let $I$ be prime.` about an ideal.) -/
def adjectiveNoun (vs : List Codes) (w : Codes) : Option (List Codes) :=
  if !vs.all (numberLetter [w]) then none else
  if w == w!"odd" then some ph!"an odd integer" else if w == w!"even" then some ph!"an even integer"
  else if w == w!"prime" then some ph!"a prime" else if w == w!"irrational" then some ph!"an irrational number"
  else if w == w!"rational" then some ph!"a rational number" else if w == w!"real" then some ph!"a real number"
  else if w == w!"composite" then some ph!"a composite number" else none

/-- `A sequence $(x_n)$ of real numbers converges if …`: `Let $(x_n)$ be a sequence of real numbers.`, and
the rest about the object. A noun phrase without a letter is about every such object. -/
def genericStep (c : Ctx) (is : Items) : Step :=
  match is with
  | .wd a t :: r =>
    if ![w!"a", w!"an", w!"every", w!"each", w!"any"].contains a then [] else
    let i := r.findIdx fun x => x.isIn verbWords
    let subj := r.take i
    let vp := r.drop i
    if subj.isEmpty || vp.isEmpty || has [w!"which", w!"that", w!"whose", w!"such", w!"where", w!"if", [44], w!"and", w!"or"] subj ||
        vp.head?.any (·.isIn [w!"exists", w!"exist"]) then [] else
    -- (`every $x\in S$ is positive if and only if $a>1$`: the link joins the statement about all of them to what follows)
    let named : List Codes := match subj.find? (·.isM) with | some (.mt ts) => introduces c ts | _ => []
    let apart : Bool := match cut (iffWords ++ [ph!"only if", ph!"only when", ph!"implies"]) vp with
      | some (_, _, y) => !(has [w!"it", w!"its"] y || named.any (lettersIn y).contains)
      -- (`each element $x$ of $A$ is less than $1$, and $B$ is not empty`)
      | none => !named.isEmpty && standsApart named vp
    if apart then [] else
    let ns := subj.takeWhile (!·.isM)
    let vowel := (r.head?.any fun x => match x.key with | k :: _ => [97, 101, 105, 111].contains k | [] => false)
    let art : List Codes := if [w!"a", w!"an"].contains a then [a] else [if vowel then w!"an" else w!"a"]
    match subj.drop ns.length with
    | .mt ts :: more =>
      -- (`an integer greater than $n$ is positive`: the formula is the object of the word before it, and the noun has no letter)
      if [w!"a", w!"an"].contains a && c.inResult && more.isEmpty && (introduces c ts).isEmpty && ns.getLast?.any (Grammar.objectWord ·.key) then
        [[say t.pos ph!"every" ++ r]] else
      if (introduces c ts).isEmpty || has goesOn ns || !c.mayLet (introduces c ts) then [] else
      let obj : Item := match mapName ts with
        | some f => fm t.pos f
        | none => match splitTop isRelTok (bodyOf ts) with
          | some (l, _, _) => fm t.pos l
          | none => .mt ts
      if (relsOf ts).length > 1 && (mapName ts).isNone then [] else
      [[say t.pos ph!"let" ++ [.mt ts] ++ say t.pos ph!"be" ++ say t.pos art ++ ns ++ more, obj :: vp]]
    | _ =>
      if [w!"a", w!"an"].contains a && c.inResult then [[say t.pos ph!"every" ++ r]] else []
  | _ => []

/-- A condition about an object that it introduces with its noun, `an integer $n$ is even`: the object as a sentence of its own, `Let $n$ be an
integer.`, and what is said of it, `$n$ is even`. Also of `two integers $a$ and $b$`. An object without a name, `an integer is even`, gets a letter
that the sentence `whole` does not have. -/
def objectClause (c : Ctx) (whole is : Items) : Option (Items × Items) := do
  let p := posOf is
  let i := is.findIdx fun x => x.isIn verbWords
  let subj := (is.take i).drop 1
  let vp := is.drop i
  if subj.isEmpty || vp.isEmpty then none
  if is.head?.any (·.key == w!"two") then
    let ns := subj.takeWhile (!·.isM)
    let .mt a :: j :: .mt b :: more := subj.drop ns.length | none
    let ls := introduces c a ++ introduces c b
    if ns.isEmpty || has goesOn ns || has [w!"distinct", w!"different", w!"consecutive"] ns || j.key != w!"and" || (single a).isNone || (single b).isNone ||
      ls.eraseDups.length != 2 || has [w!"which", w!"that", w!"whose", w!"such", w!"where", [44], w!"and", w!"or"] more || !vp.head?.any (·.isIn pluralVerbs) then none
    let objs : Items := [.mt a, j, .mt b]
    some (say p ph!"let" ++ objs ++ say p ph!"be" ++ ns ++ more, objs ++ vp)
  else
    if !is.head?.any (·.isIn [w!"a", w!"an"]) then none
    if has [w!"which", w!"that", w!"whose", w!"such", w!"where", w!"with", w!"if", [44], w!"and", w!"or"] subj || subj.any (·.isM) then
      match genericStep c is with
      | [[l, r]] => some (l, r)
      | _ => none
    else
      if vp.head?.any (·.isIn [w!"exists", w!"exist", w!"has", w!"have"]) then none
      let [x] := fresh c whole 1 | none
      let obj := fm p [x]
      some (say p ph!"let" ++ [obj] ++ say p ph!"be" ++ is.take i, obj :: vp)

/-- Whether an earlier sentence that is not read has introduced one of the letters `vs` of the formulas `xs`, or a name with a number as index in them (`K_1`). -/
def Ctx.meant (c : Ctx) (xs : List (List PTok)) (vs : List Codes) : Bool :=
  !c.unread.isEmpty && (vs.any c.unread.contains || (xs.flatMap numbered).any c.unread.contains)

/-- A condition that introduces its object (`$x$ is a real number`, `$n$ is odd`, `$f\colon X\to Y$ is
injective`, `$x\in A$`) as a sentence of its own. -/
def introduction (c : Ctx) (is : Items) : Option (List Items) :=
  let p := posOf is
  let pair : Option (List (List PTok) × Items) := match is with
    | [.mt x] => some ([x], [])
    | .mt x :: .wd v t :: r => if v == w!"is" || v == w!"are" then some ([x], .wd v t :: r)
        else if v == w!"and" then (match r with
          | .mt y :: .wd v' t' :: r' => if v' == w!"are" then some ([x, y], .wd v' t' :: r') else none
          | _ => none) else none
    | .mt x :: .ot _ :: .mt y :: .wd a _ :: .mt z :: .wd v t :: r => if a == w!"and" && v == w!"are" then some ([x, y, z], .wd v t :: r) else none
    | _ => none
  match pair with
  | none => none
  | some (xs, vp) =>
    let ls := xs.map (introduces c)
    if ls.any (·.isEmpty) || ls.flatten.eraseDups.length != ls.flatten.length then none else
    let subj := is.take (is.length - vp.length)
    let lets (np : Items) : Items := say p ph!"let" ++ subj ++ say p ph!"be" ++ np
    match vp with
    | [] => if c.meant xs ls.flatten then none else
      if xs.any fun x => isStatement x || isSignature x then some [say p ph!"let" ++ subj] else none
    | v :: r =>
      -- (`is an integer not divisible by $p$`: the `not` is part of the noun phrase)
      let inside : Bool := r.head?.any (·.isIn [w!"a", w!"an"]) && r.findIdx (·.key == w!"not") ≥ 2
      if has [w!"or"] r || (has [w!"not"] r && !inside) then none else
      let one := v.key == w!"is"
      match r with
      | [.wd a _] =>
        -- (an adjective alone)
        if xs.all (fun x => (mapName x).isSome || isSignature x) then
          (if eachAdjective r then some (xs.map fun x => say p ph!"let" ++ [.mt x] ++ say p ph!"be" ++ r) else none)
        else match adjectiveNoun ls.flatten a with
          | some np =>
            if !c.meant xs ls.flatten && xs.all fun x => (relsOf x).all isBound then
              some (xs.map fun x => say p ph!"let" ++ [.mt x] ++ say p ph!"be" ++ say p np)
            else none
          | none => if one || (Grammar.DefForm.singular a).isNone then none else some [lets r]
      | .wd a _ :: _ => if [w!"a", w!"an", w!"the"].contains a == one then some [lets r] else none
      -- (`$A$ and $B$ are $n\times n$ matrices`)
      | .mt _ :: .wd n _ :: _ => if !one && (Grammar.DefForm.singular n).isSome then some [lets r] else none
      | _ => none

/-- The kind of number that an adjective is said of: `$n$ is even` of an integer, `$x$ is irrational` of a real number. -/
def adjectiveKind (w : Codes) : Option (List Codes) :=
  if [w!"odd", w!"even", w!"prime", w!"composite"].contains w then some ph!"an integer"
  else if [w!"rational", w!"irrational"].contains w then some ph!"a real number" else none

/-- In a proof, what an adjective alone says of new letters, `$n$ is even`, `$m$ and $n$ are odd`: the letters with the kind of number that it is said of (`Let $n$
be an integer.`). The adjective itself stays a condition, which ends with its sentence or its case: in `If $n$ is even, then A. If $n$ is odd, then B.` nothing
is said of an integer that is even and odd. -/
def kindsAlone (c : Ctx) (is : Items) : Option (List Items) := do
  if !c.inProof then none
  let .wd a _ ← is.getLast? | none
  let kind ← adjectiveKind a
  if !(is.take 1).all (fun x => match x with | .mt ts => (single ts).isSome | _ => false) then none
  let lets ← introduction c is
  lets.mapM fun l => match l with
    | w :: x :: b :: _ => if x.isM && b.key == w!"be" then some (w :: x :: b :: say b.pos kind) else none
    | _ => none

/-- Whether the sentence `l`, `let $n$ be an integer`, only says which kind of number an adjective alone is said of (`kindsAlone`): the sentence `q` behind it has the
adjective as its condition, `if $n$ is even, then …` -/
def isKindAlone (l q : Items) : Bool := match l with
  | w :: .mt x :: b :: r =>
    let cond := dropCommaEnd ((q.drop 1).takeWhile (·.key != w!"then"))
    w.key == w!"let" && b.key == w!"be" && [ph!"an integer", ph!"a real number"].contains (r.map (·.key)) && q.head?.any (·.key == w!"if") &&
      (clausesOf cond).any fun cl => ((cl.getLast?).bind fun i => adjectiveKind i.key).isSome && (letters x).all (lettersIn cl).contains
  | _ => false

/-- The nouns that say where a number lies: `an element of $A$`, `the supremum of $A$`, `a zero of $f$`. -/
def placeNames : List Codes := [w!"element", w!"member", w!"point", w!"supremum", w!"infimum", w!"maximum", w!"minimum", w!"zero", w!"root", w!"value", w!"limit"]

/-- What the condition `cl` says of the set in which the number `v` lies: the condition in words that can introduce `v` (`$v\in A$`, also for `$v$ lies in $A$`;
`$v$ is an element of $A$`, `$v$ is a real number`). `error`: it leaves open whether `v` is an integer, and introduces nothing (`$v\notin A$`, `$v=2a$`). `none`: another
condition, also `$v\in\mathbb{Z}$`, which says what the letter says. `known`: the letters that have a meaning before. -/
def setSaid (known : List Codes) (v : Codes) (cl : Items) : Option (Except Unit Items) :=
  let isV (ts : List PTok) : Bool := single ts == some v
  let integral (ts : List PTok) : Bool := ts.all fun t => match t.tok with
    | .mvar k => Math.isIndexLetter [k]
    | .mnum _ => true
    | t => [.msym 43, .msym 45, .msym 40, .msym 41, .cmd w!"cdot"].contains t
  match cl with
  | [.mt x] => do
    let (l, t, r) ← splitTop isRelTok (bodyOf x)
    let named : Bool := ((listedIn (l.filter (·.tok != .cmd w!"not"))).getD []).contains v
    let integers : Bool := r.length ≤ 4 && r.any (·.tok == .cmd w!"mathbb") && r.any fun u => u.tok == .mvar 90 || u.tok == .mvar 78
    if t.tok == .cmd w!"in" && named && !integers then some (if l.any (·.tok == .cmd w!"not") || (relsOf x).length != 1 then .error () else .ok cl)
    else if t.tok == .cmd w!"notin" && named then some (.error ())
    -- (`$k=a$` says what `k` is, and nothing of `a`, unless `a` has a meaning; `$k=2j+1$` is an integer, as the letter says)
    else if t.tok == .msym 61 && ((named && !integral r) || (isV (formulaOf 0 r) && !integral l && (single (formulaOf 0 l)).all known.contains)) then some (.error ())
    else none
  | [.mt x, .wd a _, .wd b _, .mt s] =>
    if !isV x || isStatement s || ![(w!"is", w!"in"), (w!"lies", w!"in"), (w!"belongs", w!"to")].contains (a, b) then none else
      let p := posOf cl
      some (.ok [fm p (bodyOf x ++ [⟨.cmd w!"in", p, true⟩] ++ bodyOf s)])
  | .mt x :: .wd a _ :: r =>
    if !isV x || a != w!"is" || has [w!"integer", w!"natural", w!"prime"] r || !has ([w!"real", w!"rational", w!"irrational"] ++ placeNames) r then none
    else some (if has [w!"not"] r then .error () else .ok cl)
  | _ => none

/-- The index letters that the condition `cl` introduces with a bound alone, `m` of `$m>1$`: nothing but the letter says that `m` is an integer. -/
def boundOnly (c : Ctx) (cl : Items) : List Codes := match cl with
  | [.mt x] => if !(relsOf x).isEmpty && (relsOf x).all isBound then (introduces c x).filter Math.isIndexLetter else []
  | _ => []

/-- The conditions `cls` of one sentence in an order in which each new letter is introduced by the one that says what it is: `$m\in A$` in front of `$m>1$`, which alone
would make an integer of `m`. `none`: a later condition says that `m` lies in no such set or gives it a value (`$m>1$ and $m\notin A$`), and nothing says what it is. -/
def placesFirst (c : Ctx) (cls : List Items) : Option (List Items) :=
  let rec go : Nat → Ctx → List Items → Option (List Items)
    | f + 1, c, cl :: rest =>
      let vs := boundOnly c cl
      match (rest.zipIdx.findSome? fun (r, k) => vs.findSome? fun v => (setSaid c.avoid v r).map (k, ·) : Option (Nat × Except Unit Items)) with
      | none => (go f { c with avoid := c.avoid ++ lettersIn cl } rest).map (cl :: ·)
      | some (_, .error _) => none
      | some (k, .ok r) =>
        -- (`Suppose that $m>1$, $B\subseteq A$ and $m\in B$.`: the set is not known in front of the bound)
        if (lettersIn r).any fun w => !vs.contains w && !c.avoid.contains w then none else
        (go f { c with avoid := c.avoid ++ lettersIn r } (cl :: rest.eraseIdx k)).map (r :: ·)
    | _, _, cls => some cls
  go (2 * cls.length + 1) c cls

/-- `Let $m>1$, and suppose that $m\in A$.`: one sentence says both, and the set comes first here too (`placesFirst`). -/
def setFirst (c : Ctx) (v : List Items) : List Items := match v with
  | l :: s :: rest => match after [ph!"let"] l, after [ph!"suppose that", ph!"assume that", ph!"suppose", ph!"assume"] s with
    | some [.mt x], some cond => match placesFirst c ([.mt x] :: clausesOf cond) with
      | some (o :: os) =>
        let more := (os.map fun q => say (posOf s) ph!"suppose that" ++ q) ++ rest
        match o with
        | [.mt y] => if y == x then v else (say (posOf l) ph!"let" ++ o) :: more
        | .mt y :: .wd _ t :: np => (say (posOf l) ph!"let" ++ .mt y :: say t.pos ph!"be" ++ np) :: more
        | _ => v
      | _ => v
    | _, _ => v
  | _ => v

/-- `If $x$ is a real number and $x>1$, then B`, `If an integer $n$ is even, then B`: the objects that the condition introduces first
(`Let $x$ be a real number.`), then what remains of it. The objects of a statement's front are
variables of the result either way. -/
def introductionStep (c : Ctx) (is : Items) : Step :=
  let (pre, b) := front 4 is
  match pre with
  | .wd f _ :: r =>
    if f != w!"if" then [] else
    match r.findIdx? (·.key == w!"then") with
    | none => []
    | some i =>
      let cond := dropCommaEnd (r.take i)
      let more := r.drop (i + 1)
      match placesFirst c (clausesOf cond) with
      | none => []
      | some parts =>
      let step (s : Ctx × List Items × List Items) (cl : Items) : Ctx × List Items × List Items :=
        let (c, lets, rest) := s
        if let some l := kindsAlone c cl then ({ c with avoid := c.avoid ++ lettersIn cl }, lets ++ l, rest ++ [cl]) else
        match introduction c cl with
        | some l => ({ c with avoid := c.avoid ++ lettersIn cl }, lets ++ l, rest)
        | none => match objectClause c is cl with
          | some (l, r) => ({ c with avoid := c.avoid ++ lettersIn l }, lets ++ [l], rest ++ [r])
          | none => (c, lets, rest ++ [cl])
      let (_, lets, rest) := parts.foldl step (c, [], [])
      if lets.isEmpty || !c.mayLet (lets.flatMap lettersIn) then [] else
      -- (`If $a>2$, then $A$, while if $a<0$, then $B$.`: two statements, and the condition of the first one does not hold in the second, `Flex.ifsForm`. Words like
      -- `but if moreover $a>3$` add to it)
      let links : List (List Codes) := ph!"; if" :: [[44], [59]].flatMap fun s => [w!"while", w!"whereas", w!"but"].map fun w => [s, w, w!"if"]
      let apart : Bool := match cut links (more ++ b) with
        | some (_, _, r) => !has [w!"moreover", w!"further", w!"furthermore", w!"also", w!"addition", w!"additionally"] (r.take 6)
        | none => false
      if apart && lets.any (fun l => match l with | [_, .mt x] => isStatement x | _ => false) then [] else
      -- (`if $f$ and $g$ are functions and $g(0)>0$, then …` about a known `f`: the noun introduces `g`, not the formula behind it)
      let named (cl : Items) : List Codes := match cl.findIdx? (·.isIn [w!"are"]) with
        | some k => match ((cl.drop (k + 1)).takeWhile fun i => match i with | .wd w _ => !goesOn.contains w | _ => false).getLast? with
          | some (.wd w _) => if (Grammar.DefForm.singular w).isSome then (cl.take k).flatMap fun i => match i with | .mt ts => introduces c ts | _ => [] else []
          | _ => []
        | none => []
      if parts.zipIdx.any fun (cl, i) => (introduction c cl).isNone && (named cl).any fun v => (parts.drop (i + 1)).any fun r => match r with
          | [.mt ts] => (introduces c ts).contains v
          | _ => false then [] else
      -- (`if $a<y$ and $b<y$ for infinitely many integers $y$, then …`: the range is about both)
      if rest.any fun r => match cutLast [ph!"for"] r with
        | some (_, _, q) => (newLetters { c with avoid := [] } q).any (lets.flatMap lettersIn).contains
        | none => false then [] else
      -- (`if $n$ has a divisor $d$ and $d>1$, then …`: the words introduce `d`, and not the formula that goes on with it)
      if rest.any fun r => (introducedLetters r).any (lets.flatMap lettersIn).contains then [] else
      let p := posOf b
      let tail : Items := match rest with
        | [] => more ++ b
        | r0 :: rs => say p ph!"if" ++ r0 ++ rs.flatMap (say p ph!"and" ++ ·) ++ say p ph!", then" ++ more ++ b
      [lets ++ [tail]]
  | _ => []

/-- The size in front of a noun, `$n\times n$ matrix`: a formula with `\times` and without a relation. -/
def isSize (ts : List PTok) : Bool :=
  let b := bodyOf ts
  b.any (·.tok == .cmd w!"times") && !b.any (isRelTok ·.tok)

/-- The words of a noun phrase in front of its objects, also with a size, `an $n\times n$ matrix`. -/
def nounWords : Items → Items
  | .mt ts :: .wd w t :: r => if isSize ts && !goesOn.contains w then .mt ts :: .wd w t :: nounWords r else []
  | .wd w t :: r => if !goesOn.contains w || [w!"a", w!"an"].contains w then .wd w t :: nounWords r else []
  | .ot t :: r => if t.tok == .punct 45 then .ot t :: nounWords r else []
  | _ => []

/-- The object of a noun phrase as an introduction: `integers $a$ and $b$, not both zero` as `let $a$ and $b$ be integers, not both zero`. `plural`: the
phrase may name several objects without an article. A noun in the singular says what its first object is, `an integer $n$ and $x>0$`: `let $n$ be an integer`,
`let $x>0$`. Of `an integer $a>0$ and $b$` the words do not say what `b` is. -/
def letOf (c : Ctx) (p : Nat) (plural : Bool) (np : Items) : Option (List Items) := do
  -- (`every $x\in A$ and every $y\in B$`: two phrases, no `let` of one noun)
  if (List.range np.length).any fun j => (np[j]?).any (·.isIn [w!"and", [44]]) && (np[j + 1]?).any (·.isIn [w!"every", w!"each", w!"any", w!"all", w!"for"]) then none
  let ns := nounWords np
  let objs := (np.drop ns.length).takeWhile fun x => x.isM || x.isIn [[44], w!"and"]
  let objs := match objs.getLast? with | some l => if l.isM then objs else (objs.reverse.dropWhile (!·.isM)).reverse | none => []
  let conds := np.drop (ns.length + objs.length)
  let ms := objs.filterMap fun x => match x with | .mt ts => some ts | _ => none
  if ms.isEmpty || ms.any (fun ts => (introduces c ts).isEmpty) then none
  let l := say p ph!"let" ++ objs
  if ns.isEmpty then (if conds.isEmpty then some [l] else none) else
  let h := ((ns.getLast?).map (·.key)).getD []
  let many := (Grammar.DefForm.singular h).isSome
  let article := has [w!"a", w!"an"] ns
  let ofOne : Items := if article then ns else
    say p [if (ns.head?.any fun x => match x.key with | k :: _ => [97, 101, 105, 111].contains k | [] => false) then w!"an" else w!"a"] ++ ns
  if (article || !many) && ms.length > 1 then
    if (ms.drop 1).any (fun ts => (singles ts).isSome) then none
    let first := objs.takeWhile (·.isM)
    let more := (objs.drop first.length).dropWhile (!·.isM)
    return [say p ph!"let" ++ first ++ say p ph!"be" ++ ofOne, say p ph!"let" ++ more ++ conds]
  if article then some [l ++ say p ph!"be" ++ ns ++ conds] else
  if many && !plural then none
  -- (`for all functions $f$ on $A$`: `$f$` is a function. A list `$x_1,\ldots,x_n$` stands for several objects)
  let one := (ms.flatMap (introduces c)).length == 1 && !(ms.any (·.any fun t => isDots [t]))
  let ns' := if many then (if one then (singularNP ns).getD ns else ns) else ofOne
  some [l ++ say p ph!"be" ++ ns' ++ conds]

/-- `a prime $p$ dividing $n$`, `every integer $d$ dividing $n$`, `a prime not dividing $n$`: `that divides $n$`, `that does not divide $n$`. Behind the noun, or behind its
letters. Not `the remainder on dividing $n$ by $3$`. -/
def dividingStep (is : Items) : Step := (do
  let k ← is.findIdx? (·.key == w!"dividing")
  let .mt x :: r := is.drop (k + 1) | none
  if isStatement x || r.head?.any (·.key == w!"by") then none
  let front := is.take k
  let (no, front) := match front.getLast? with
    | some i => if i.key == w!"not" then (true, front.dropLast) else (false, front)
    | none => (false, front)
  let named := (front.reverse.dropWhile fun i => i.isM || i.isIn [[44], w!"and"])
  let noun ← named.head?
  if !(named.length == front.length || front.getLast?.any (·.isM)) then none
  let one := noun.isIn [w!"prime", w!"integer", w!"number", w!"divisor"]
  if !one && !noun.isIn [w!"primes", w!"integers", w!"numbers", w!"divisors"] then none
  let p := ((is[k]?).map (·.pos)).getD 0
  some [front ++ say p (match one, no with
    | true, false => ph!"that divides"
    | true, true => ph!"that does not divide"
    | false, false => ph!"that divide"
    | false, true => ph!"that do not divide") ++ .mt x :: r] : Option (List Items)).toList

/-- `Consider a real number $x>1$.`, `Take $x\in A$.`, `Fix integers $m$ and $n$.`, `Consider two distinct points $x$ and $y$ of $A$.`: `Let $x>1$ be a real
number.`, …; `Fix $x\in A$ and $y\in B$ with $x<y$.`, `Fix $x\in A$ satisfying $x>0$.` In a proof, `take` and `choose` may stand for an object that exists: there only `fix` is read. Several objects, `a group $G$ and a set $S$`,
are one sentence for each. -/
def considerStep (c : Ctx) (is : Items) : Step := (do
  let free := c.inResult && !c.inProof
  let r ← after ([ph!"let us fix", ph!"we fix", ph!"fix"] ++ if free then [ph!"let us consider", ph!"let us take", ph!"we consider", ph!"we take",
    ph!"consider", ph!"take", ph!"choose", ph!"pick"] else []) is
  let p := posOf is
  let rec go : Nat → Ctx → Items → Option (List Items)
    | 0, _, _ => none
    | f + 1, c, r => do
      let r := (after [ph!"any", ph!"an arbitrary", ph!"arbitrary"] r).getD r
      match r with
      | .mt _ :: _ =>
        let objs := r.takeWhile fun x => x.isM || x.isIn [[44], w!"and"]
        let more := r.drop objs.length
        if !(objs.getLast?).any (·.isM) || !(objs.all fun x => match x with | .mt ts => !(introduces c ts).isEmpty | _ => true) then none
        match more with
        | [] => some [say p ph!"let" ++ objs]
        | i :: φ => if i.isIn [w!"with", w!"such"] then some [say p ph!"let" ++ r] else
          if i.isIn [w!"satisfying"] then some [say p ph!"let" ++ objs ++ say i.pos ph!"with" ++ φ] else none
      | _ =>
        if r.head?.any (·.isIn [w!"the", w!"some", w!"now"]) then none
        -- (`a group $G$ and a set $S$`)
        match (List.range r.length).find? fun k => (r[k]?).any (·.isIn [w!"and"]) && (r[k + 1]?).any (·.isIn [w!"a", w!"an"]) && k > 0 && (r[k - 1]?).any fun x => x.isM || x.isIn [[44]] with
        | some k =>
          let a ← letOf c p true (dropCommaEnd (r.take k))
          let more ← go f { c with avoid := c.avoid ++ a.flatMap lettersIn } (r.drop (k + 1))
          some (a ++ more)
        | none => letOf c p true r
  go 4 c r : Option (List Items)).toList

/-- `for an arbitrary integer $n$`, `for arbitrary $x,y\in A$`: for every one. `for a suitable $a>0$`, `for a certain integer $n$`, `for some
suitable $n$`: for some one. `Then given $x\in A$, B`, `A if and only if given any $x\in A$, B`: `for every $x\in A$`, as at the start of a sentence. -/
def determinerStep (c : Ctx) (is : Items) : Step :=
  let words : List (List Codes × List Codes) := [(ph!"for an arbitrary", ph!"for every"), (ph!"for arbitrary", ph!"for all"),
    (ph!"for any given", ph!"for any"), (ph!"for every given", ph!"for every"), (ph!"for each given", ph!"for each"), (ph!"for all given", ph!"for all"),
    (ph!"for a suitable", ph!"for some"), (ph!"for some suitable", ph!"for some"), (ph!"for suitable", ph!"for some"),
    (ph!"for a certain", ph!"for some"), (ph!"for some certain", ph!"for some"), (ph!"for certain", ph!"for some")]
  let new (x : Item) : Bool := match x with | .mt ts => !(introduces c ts).isEmpty | _ => false
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := (words.findSome? fun (w, out) => (after [w] (i :: rest)).map fun r => acc.reverse ++ say i.pos out ++ r) <|> do
        -- (`given` in front of a statement: a phrase with a new letter, and then a comma or a clause)
        if i.key != w!"given" || !(acc.head?).any (·.isIn [w!"then", w!"that", w!"iff", w!"if"]) then none
        let r := (after [ph!"any", ph!"an", ph!"a"] rest).getD rest
        let x ← r.find? (·.isM)
        if !new x then none
        let many := r.length == rest.length && !(r.head?.any (·.isM))
        some (acc.reverse ++ say i.pos (if many then ph!"for all" else ph!"for every") ++ r)
      match here with
      | some r => some r
      | none => go (i :: acc) rest
  match go [] is with | some r => [[r]] | none => []

/-- `For all integers $a$ and $b$, not both zero, B`, `Given real numbers $x<y$, B`: `Let $a$ and $b$ be
integers, not both zero.`, and `B`. -/
def frontToLet (c : Ctx) (is : Items) : Step :=
  let given := (after [ph!"given"] is).isSome
  let r? : Option Items := after [ph!"for all", ph!"for every", ph!"for each", ph!"for any", ph!"given any", ph!"given"] is
  match r? with
  | none => []
  | some r =>
    let plural := starts ph!"for all" is || starts ph!"for any" is || given
    -- (the last comma before the statement that the noun phrase can end at)
    match (List.range r.length).find? fun i => (r[i]?).any (·.key == [44]) && startsClause (r.drop (i + 1)) with
    | none => []
    | some i =>
      if !c.mayLet (lettersIn (r.take i)) then [] else (letOf c (posOf is) plural (r.take i)).toList.map (· ++ [r.drop (i + 1)])

/-- `If $f\colon A\to B$ is a function, then $f(x)\ge0$ for all $x$, and $f(0)=0$.`: `Let $f\colon A\to B$ be a function.`, and the statements behind it, where one of them has a
range of its own. -/
def signatureToLet (c : Ctx) (is : Items) : Step := match is with
  | .wd i t :: .mt ts :: .wd v _ :: r =>
    if i != w!"if" || v != w!"is" || !c.inResult || c.defining then [] else
    match mapName ts, cut [ph!", then"] r with
    | some f, some (np, _, b) =>
      let several : Bool := (cutClause b).isSome && has [w!"for", w!"every", w!"all", w!"each", w!"any"] b && !has [w!"if", w!"iff", w!"whenever", w!"unless", w!"or"] b
      if !np.head?.any (·.isIn [w!"a", w!"an"]) || np.length < 2 || !(np.all fun x => match x with
          | .wd w _ => ![w!"and", w!"or", w!"not", w!"with", w!"such", w!"that", w!"which", w!"whose"].contains w
          | _ => false) || !several || !c.mayLet (letters f) then []
      else [[say t.pos ph!"let" ++ [.mt ts] ++ say t.pos ph!"be" ++ np, b]]
    | _, _ => []
  | _ => []

/-- `Each element $x$ of $A$ is positive`: `every element $x$ of $A$ is positive`. -/
def eachStep (pre b : Items) : Step := match b with
  | .wd w t :: r => if w == w!"each" && !r.head?.any (·.key == w!"of") then [[pre ++ say t.pos ph!"every" ++ r]] else []
  | _ => []

/-- The noun phrase `np` with a letter for its object, the one that it names or a new one, and the statement that the object `vp`: `element $x$ of $S$
such that $x$ is negative`. Not where a condition or another statement follows, which may be about each object or not. -/
def objectSuch (c : Ctx) (p : Nat) (np vp : Items) : Option Items := do
  if np.isEmpty || vp.length < 2 || !(vp.head?.any fun i => i.isIn verbWords && !i.isIn pluralVerbs) then none
  if has [[44], [59], w!"and", w!"or", w!"that", w!"which", w!"such", w!"where", w!"whose", w!"if", w!"two", w!"other", w!"one"] np then none
  if has [[44], [59], w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"then", w!"for", w!"but", w!"such"] vp then none
  -- (`no $x\in S$ satisfies $x>0$ and $x<1$`: of the object. `no element of $S$ is negative and $a>1$`: a statement of its own)
  let ls := newLetters c np
  if (afterJoins vp).any fun y => startsClause y && !(y.length == 1 && (lettersIn y).any ls.contains) then none
  -- (`no divisor of $a$ is even`: `a` is not the letter of the noun phrase, also where nothing has introduced it)
  let object : Bool := match np.findIdx? (·.isM) with
    | some (i + 1) => !ls.isEmpty && (match np[i]? with | some w => Grammar.objectWord w.key | none => false)
    | _ => false
  if object == true then none
  match ls with
  | [l] =>
    let k ← Grammar.nameTok l
    -- (`no $x\in S$ with $x>0$ is an integer`: `there is no $x\in S$ such that $x>0$ and $x$ is an integer`)
    let (np, such) : Items × Items := match np.reverse with
      | .mt f :: .wd w t :: r =>
        if [w!"with", w!"satisfying"].contains w && isStatement f && !r.isEmpty && !has [w!"or"] vp then (r.reverse, say p ph!"such that" ++ [.mt f] ++ say t.pos ph!"and")
        else (np, say p ph!"such that")
      | _ => (np, say p ph!"such that")
    if vp.head?.any (·.key == w!"satisfies") && (vp[1]?).any (·.isM) then some (np ++ such ++ vp.drop 1) else
    some (np ++ such ++ [fm p [⟨k, p, true⟩]] ++ vp)
  | [] =>
    if vp.head?.any (·.key == w!"satisfies") then none
    let i := (np.findIdx? (·.isIn [w!"of", w!"in", w!"on", w!"with", w!"from", w!"to", w!"between", w!"at", w!"over"])).getD np.length
    if i == 0 || (np.take i).any (·.isM) then none
    let [x] := fresh c (np ++ vp) 1 | none
    some (np.take i ++ [fm p [x]] ++ np.drop i ++ say p ph!"such that" ++ [fm p [x]] ++ vp)
  | _ => none

/-- `there is no integer that divides $a$`, `there is a point of $S$ that is equal to $1$`: `there is no integer $x$ such that $x$ divides $a$`. -/
def thatStep (c : Ctx) (pre b : Items) : Step := (do
  let q ← ([ph!"there is no", ph!"there exists no", ph!"there is a", ph!"there is an", ph!"there exists a", ph!"there exists an", ph!"there is some",
    ph!"there is at least one"] : List (List Codes)).find? (starts · b)
  let r := b.drop q.length
  let (np, _, vp) ← cut [ph!"that", ph!"which"] r
  let s ← objectSuch { c with avoid := c.avoid ++ lettersIn pre } (posOf b) np vp
  some [pre ++ b.take q.length ++ s] : Option (List Items)).toList

/-- The letters that a subject `np` behind `every` or `all` binds. In `every $\gamma\in\Gamma$ with $\gamma(K)=1$` it is `\gamma`, also beside a name
`\gamma_T` of the article. -/
def subjectLetters (c : Ctx) (pre np : Items) : List Codes :=
  let new := newLetters { c with avoid := c.avoid ++ lettersIn pre } np
  match np with
  | .mt ts :: w :: _ => if w.isIn [w!"with", w!"satisfying"] then headLetters ts else new
  | _ => new

/-- `Every $x\in S$ with $x>1$ satisfies $x^2>1$`, `every vertex $v$ with $d(v)=1$ is adjacent to $u$`: `for every $x\in S$ with $x>1$ we have $x^2>1$`.
Also `every $n\times n$ matrix $A$ satisfies …`, and `every real number $x$ that is not positive satisfies $x<0$ or $x=0$`. -/
def everyStep (c : Ctx) (pre b : Items) : Step := (do
  let .wd q t :: r := b | none
  if ![w!"every", w!"each", w!"any"].contains q then none
  -- (the verb of the relative clause, and `satisfies` behind this clause)
  let clause := r.findIdx fun i => i.isIn [w!"that", w!"which"]
  let relative := (r[clause + 1]?).any (·.isIn verbWords) && !(r.take clause).any (·.isIn verbWords)
  let first := if relative then clause + 2 else 0
  let v := first + (← (r.drop first).findIdx? (·.isIn verbWords))
  let np := r.take v
  let vp := r.drop v
  if relative && !(vp.head?.any (·.key == w!"satisfies") && (vp[1]?).any (·.isM) && (vp.drop 1).all fun i => i.isM || i.isIn [w!"and", w!"or"]) then none
  let sized := np.head?.any fun x => match x with | .mt ts => isSize ts | _ => false
  if !(sized || relative || has [w!"with", w!"satisfying"] np) || vp.length < 2 || !(vp.head?.any fun i => !i.isIn pluralVerbs) then none
  if has [[44], [59], w!"that", w!"which", w!"such", w!"where", w!"whose", w!"if"] (if relative then np.take clause ++ np.drop (clause + 1) else np) then none
  if has beyondOne vp then none
  let [l] := subjectLetters c pre (if sized then np.drop 1 else np) | none
  if (afterJoins vp).any fun y => startsClause y && !(lettersIn y).contains l then none
  let k ← Grammar.nameTok l
  let front := pre ++ say t.pos ph!"for every" ++ np
  if vp.head?.any (·.key == w!"satisfies") && (vp[1]?).any (·.isM) then some [front ++ say t.pos ph!"we have" ++ vp.drop 1] else
  some [front ++ say t.pos ph!"," ++ [fm t.pos [⟨k, t.pos, true⟩]] ++ vp] : Option (List Items)).toList

/-- `Every real number is positive, negative or zero`, `every integer that is not odd is even or zero`, `all elements of $S$ are even, prime or negative`: `for every real number $x$,
$x$ is positive, negative or zero`. For a list of words behind the verb, and only where the sentence ends with it: a condition may be about each object or about all of them. -/
def everyListStep (c : Ctx) (pre b : Items) : Step := (do
  let .wd q t :: r := b | none
  let many := q == w!"all"
  if !many && ![w!"every", w!"each", w!"any"].contains q then none
  let verb := if many then w!"are" else w!"is"
  let v := r.length - 1 - (← r.reverse.findIdx? (·.key == verb))
  let np := r.take v
  let list := r.drop (v + 1)
  let others : List Codes := [[59], w!"that", w!"which", w!"such", w!"where", w!"whose", w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"then", w!"for", w!"but",
    w!"so", w!"hence", w!"thus", w!"therefore", w!"consequently", w!"moreover", w!"also", w!"because", w!"since", w!"with", w!"every", w!"each", w!"any", w!"all", w!"some", w!"no",
    w!"there", w!"a", w!"an", w!"the", w!"we", w!"it", w!"they", w!"only", w!"both"]
  if !has [w!"or", w!"and", w!"nor"] list || list.any (·.isM) || has (others ++ verbWords) list then none
  -- (`positive or negative or zero`: `positive, negative or zero`)
  let alts := (list.filter (·.key == w!"or")).length
  let rec commas : Nat → Items → Items
    | n + 2, a :: o :: r => if o.key == w!"or" then (if a.key == [44] then [a] else a :: say o.pos ph!",") ++ commas (n + 1) r else a :: commas (n + 2) (o :: r)
    | _, is => is
  let list := if has [w!"and"] list then list else commas alts list
  -- (the noun, and what stands behind it: `of $S$`, `that is not odd`)
  let i := (np.findIdx? (·.isIn [w!"of", w!"in", w!"on", w!"with", w!"from", w!"to", w!"between", w!"at", w!"over", w!"that", w!"which"])).getD np.length
  let noun := np.take i
  let behind := np.drop i
  if noun.isEmpty || noun.any (·.isM) || has [[44], [59], w!"and", w!"or", w!"such", w!"where", w!"whose", w!"if", w!"two", w!"other", w!"one", w!"these", w!"those"] np ||
    has [w!"but", w!"except", w!"many", w!"few", w!"almost", w!"nearly", w!"not", w!"three", w!"the"] noun then none
  let clause := behind.head?.any (·.isIn [w!"that", w!"which"])
  if (behind.filter (·.isIn verbWords)).length != (if clause then 1 else 0) || (clause && !(behind[1]?).any (·.isIn verbWords)) then none
  let noun ← if many then do
      let .wd n t ← noun.getLast? | none
      let one ← Grammar.DefForm.singular n
      some (noun.dropLast ++ [.wd one { t with tok := .word one }])
    else some noun
  let behind := if many then behind.map fun i => if i.key == w!"are" then .wd w!"is" (W i.pos w!"is") else i else behind
  if behind.any fun i => i.isIn pluralVerbs then none
  let [x] := fresh { c with avoid := c.avoid ++ lettersIn pre } b 1 | none
  let p := t.pos
  some [pre ++ say p ph!"for every" ++ noun ++ [fm p [x]] ++ behind ++ say p ph!"," ++ [fm p [x]] ++ say p ph!"is" ++ list] : Option (List Items)).toList

/-- `All $x\in S$ with $x>1$ satisfy $x^2>1$`, `all elements $x$ of $S$ satisfy $x>0$`: `for all $x\in S$ with $x>1$ we have $x^2>1$`. -/
def allStep (c : Ctx) (pre b : Items) : Step := (do
  let .wd q t :: r := b | none
  if q != w!"all" then none
  let v ← r.findIdx? (·.key == w!"satisfy")
  let np := r.take v
  let vp := r.drop (v + 1)
  if !vp.head?.any (·.isM) || np.head?.any (·.key == w!"of") then none
  if has [[44], [59], w!"that", w!"which", w!"such", w!"where", w!"whose", w!"if", w!"but", w!"except"] np then none
  if has beyondOne vp then none
  let sized := np.head?.any fun x => match x with | .mt ts => isSize ts | _ => false
  let ls := subjectLetters c pre (if sized then np.drop 1 else np)
  if ls.isEmpty || (afterJoins vp).any (fun y => startsClause y && !(lettersIn y).any ls.contains) then none
  some [pre ++ say t.pos ph!"for all" ++ np ++ say t.pos ph!"we have" ++ vp] : Option (List Items)).toList

/-- `No element of $S$ is negative`, `no prime $p>2$ is even`, `none of the roots of $f$ is an integer`: `there is no element $x$ of $S$ such that $x$ is
negative`. -/
def noStep (c : Ctx) (pre b : Items) : Step := (do
  let b ← match after [ph!"none of the"] b with
    | some r => do
      -- (`none of the elements of $S$`)
      let k := (r.findIdx? (·.isIn [w!"of", w!"in", w!"on", w!"with", w!"is", w!"are"])).getD 0
      let .wd n t ← (if k == 0 then none else r[k - 1]?) | none
      let one ← Grammar.DefForm.singular n
      some (say (posOf b) ph!"no" ++ r.take (k - 1) ++ [.wd one { t with tok := .word one }] ++
        (r.drop k).map fun i => if i.key == w!"are" && !((r.drop k).takeWhile (·.key != w!"are")).any (·.key == w!"is") then .wd w!"is" (W i.pos w!"is") else i)
    | none => some b
  let .wd q t :: r := b | none
  if q != w!"no" then none
  let v ← r.findIdx? (·.isIn verbWords)
  let s ← objectSuch { c with avoid := c.avoid ++ lettersIn pre } t.pos (r.take v) (r.drop v)
  some [pre ++ say t.pos ph!"there is no" ++ s] : Option (List Items)).toList

/-- `$A$ is not empty, but not every element of $A$ is positive`, `$A$ is not empty and not every element of $A$ is positive`: two statements. Not behind a condition or
a range, which may be about both. -/
def butNotEvery (is : Items) : Step := (do
  let (a, w, r) ← cut [ph!", but not every", ph!", but not all", ph!", and not every", ph!", and not all", ph!"but not every", ph!"but not all", ph!"and not every", ph!"and not all"] is
  let outer : List Codes := [w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"for", w!"every", w!"each", w!"all", w!"any", w!"some", w!"no", w!"or",
    w!"there", w!"suppose", w!"assume", w!"let", w!"since", w!"because", w!"as", w!"where", w!"with", [59]]
  if has outer a || has [[44], [59], w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"and", w!"or", w!"but"] r || !startsClause ((after [ph!"then"] a).getD a) then none
  some [a, say (posOf r) (w.drop (w.length - 2)) ++ r] : Option (List Items)).toList

/-- `Some element of $S$ is negative`, `at least one prime $p$ divides $n$`: `there is an element $x$ of $S$ such that $x$ is negative`. Not with another
quantifier after the verb (`some element of $S$ divides every element of $T$`), nor of several objects (`some elements of $S$ are negative`). -/
def someStep (c : Ctx) (pre b : Items) : Step := (do
  let r ← after [ph!"some", ph!"at least one"] b
  let v ← r.findIdx? (·.isIn verbWords)
  let np := r.take v
  let vp := r.drop v
  if np.head?.any (·.key == w!"of") || !(vp.head?.any fun i => !i.isIn pluralVerbs) || has [w!"every", w!"each", w!"all", w!"any", w!"no", w!"some"] vp then none
  let p := posOf b
  let s ← objectSuch { c with avoid := c.avoid ++ lettersIn pre } p np vp
  let article : List Codes := match s.head? with
    | some (.wd (k :: _) _) => if [97, 101, 105, 111].contains k then ph!"an" else ph!"a"
    | _ => []
  some [pre ++ say p ph!"there is" ++ say p article ++ s] : Option (List Items)).toList

/-- `The sum of a rational number and an irrational number is irrational`: a letter for each. -/
def operationStep (c : Ctx) (is : Items) : Step := (do
  let ops : List (Codes × List PTok) := [(w!"sum", [⟨.msym 43, posOf is, true⟩]), (w!"product", [⟨.cmd w!"cdot", posOf is, true⟩]),
    (w!"difference", [⟨.msym 45, posOf is, true⟩])]
  let (o, r) ← match is with
    | .wd t _ :: .wd o _ :: .wd f _ :: r => if t == w!"the" && f == w!"of" then some (o, r) else none
    | _ => none
  let (_, op) ← ops.find? (·.1 == o)
  let i := r.findIdx fun x => x.isIn verbWords
  let subj := r.take i
  let vp := r.drop i
  if vp.isEmpty || subj.any (·.isM) || has [[44], w!"with", w!"such", w!"that", w!"which", w!"or"] subj then none
  let p := posOf is
  let [x, y] := fresh c is 2 | none
  let value := fm p ([x] ++ op ++ [y])
  let objs ← match after [ph!"two", ph!"any two"] subj with
    | some np => if np.isEmpty || has [w!"and", w!"consecutive", w!"distinct", w!"different"] np then none else
        some [say p ph!"let" ++ [fm p [x]] ++ say p ph!"and" ++ [fm p [y]] ++ say p ph!"be" ++ np]
    | none => do
      let (a, _, b) ← cut [ph!"and"] subj
      if !(a.head?.any (·.isIn [w!"a", w!"an"]) && b.head?.any (·.isIn [w!"a", w!"an"])) || has [w!"and"] b then none
      some [say p ph!"let" ++ [fm p [x]] ++ say p ph!"be" ++ a, say p ph!"let" ++ [fm p [y]] ++ say p ph!"be" ++ b]
  some (objs ++ [value :: vp]) : Option (List Items)).toList

/-- `The following are equivalent: A; B; C.` in one sentence: each statement is equivalent to the next. -/
def equivalentStep (pre b : Items) : Step := (do
  let r ← after [ph!"the following are equivalent :", ph!"the following statements are equivalent :", ph!"the following conditions are equivalent :",
    ph!"the following properties are equivalent :"] b
  let rec parts : Items → Items → List Items
    | cur, [] => [cur]
    | cur, i :: rest => if i.key == [59] then cur :: parts [] rest else parts (cur ++ [i]) rest
  let ps := (parts [] r).map fun p => (after [ph!"and"] p).getD p
  if ps.length < 2 || !ps.all startsClause then none
  some ((List.range (ps.length - 1)).filterMap fun i => match ps[i]?, ps[i + 1]? with
    | some x, some y => some (pre ++ x ++ say (posOf y) ph!"if and only if" ++ y)
    | _, _ => none) : Option (List Items)).toList

/-- `In this case, B` after `A if and only if C`, and `The converse holds` after `If A, then B`. -/
def previousStep (c : Ctx) (is : Items) : Step :=
  let prev := items (sentenceBody c.prev)
  let (pre, b) := front 4 prev
  match after [ph!"in this case ,", ph!"in that case ,", ph!"in this case", ph!"in that case"] is with
  | some r => (do
      let (a, _, _) ← cut iffWords b
      let a := (after [ph!"we have that", ph!"we have"] a).getD a
      if !startsClause a || !startsClause r then none
      let p ← addCond pre a
      some [p ++ r] : Option (List Items)).toList
  | none =>
    if [ph!"the converse holds", ph!"the converse is true", ph!"the converse is also true", ph!"the converse also holds", ph!"the converse is true as well"].contains (is.map (·.key)) then (do
      let (a, _, r) ← cutLast [ph!"if"] pre
      let cond := dropCommaEnd r.dropLast
      if (r.getLast?.map (·.key)) != some w!"then" || !startsClause b || has binderWords (cond ++ b) then none
      let p ← addCond a b
      some [p ++ cond] : Option (List Items)).toList
    else []

/-! ### Hypotheses -/

/-- Whether the words end in a phrase that stands in front of its clause, `such that for every $x>0$`, `such that if $x>0$`: a comma or an
`and` after it is a part of the clause. -/
def openFront (cur : Items) : Bool :=
  let tail := (cur.reverse.takeWhile fun x => !x.isIn [w!"that", w!"which", w!"where", [44]]).reverse
  tail.head?.any (·.isIn [w!"for", w!"whenever", w!"when", w!"if", w!"given"]) && !tail.any (·.isIn verbWords)

/-- The objects of `Let …` one by one: `$G$ be a group, $H$ a subgroup of $G$, and $x\in G$`. A comma or an
`and` ends an object that is complete, where another one starts. After a condition, `$f$ be a function such that $f(0)=0$ and $f(1)=1$`, a
formula alone is an object only if it is one of the forms `$x\in G$`, `$U\subseteq X$`, `$g\colon A\to B$` with a new letter. -/
def objects : Nat → Items → Items → List Items
  | 0, cur, is => [cur ++ is]
  | _, cur, [] => [cur]
  | f + 1, cur, i :: rest =>
    let sep : Option Items :=
      if i.key == [44] || i.key == [59] then some ((after [ph!"and"] rest).getD rest) else if i.key == w!"and" then some rest else none
    let complete : Bool := has [w!"be"] cur || (match cur with
      | [.mt ts] => isStatement ts && !has [w!"be"] (match cut [ph!"let"] rest with | some (a, _, _) => a | none => rest)
      | .mt _ :: x :: _ => x.isIn [w!"a", w!"an", w!"the"]
      | _ => false)
    let own (ts : List PTok) : Bool := !has [w!"such", w!"with", w!"satisfying", w!"where", w!"which", w!"that"] cur || (match introOf ts with
      | some (ns, k, _) => k != 3 && (ns.flatMap letters).any fun n => !(lettersIn cur).contains n
      | none => false)
    let again (r : Items) : Bool := match r with
      | .wd l _ :: .mt _ :: _ => l == w!"let"
      | .mt ts :: r' => complete && !openFront cur && (match r' with
        | [] => (isStatement ts || (mapName ts).isSome) && own ts
        | n :: _ => n.isIn [w!"be", w!"a", w!"an", w!"the"] || (n.isIn [[44], w!"and", [59]] && isStatement ts && own ts))
      | _ => false
    match sep with
    | some r => if again r then cur :: objects f [] ((after [ph!"let"] r).getD r) else objects f (cur ++ [i]) rest
    | none => objects f (cur ++ [i]) rest

/-- `Let $a$ and $b$ be real.`, `Let $m,n$ be odd.`: `real numbers`, `odd integers` (`adjectiveNoun`). -/
def adjectiveObjects (c : Ctx) (o : Items) : Option Items := do
  let (s, _, [.wd a _]) ← cut [ph!"be"] o | none
  let run := s.filterMap fun x => match x with | .mt ts => some ts | _ => none
  let names ← run.mapM singles
  if names.flatten.any c.unread.contains then none
  if !s.all (fun x => x.isM || x.isIn [[44], w!"and"]) || names.flatten.length < 2 || run.any (fun ts => (introduces c ts).isEmpty) ||
    !names.flatten.all (numberLetter [a]) then none
  let np ← [(w!"real", ph!"real numbers"), (w!"odd", ph!"odd integers"), (w!"even", ph!"even integers")].lookup a
  some (s ++ say (posOf o) (w!"be" :: np))

/-- `Let $n$ be even.` about a new letter in a proof: `Let $n$ be an integer. Suppose that $n$ is even.` (`kindsAlone`), so that the condition ends with its case,
`Let $n$ be even. Then A. Let $n$ be odd. Then B.` `o`: the words behind `let`. -/
def letAdjective (c : Ctx) (o : Items) : Option (List Items) := match o with
  | [.mt ts, .wd b t, .wd a u] => if b != w!"be" then none else
    let said : Items := .mt ts :: say t.pos ph!"is" ++ [.wd a u]
    (kindsAlone c said).map (· ++ [say (posOf o) ph!"suppose that" ++ said])
  | _ => none

/-- One object of `Let …`: with its verb, and with a noun for an adjective alone. -/
def objectSentences (c : Ctx) (o : Items) : List Items :=
  let p := posOf o
  let l := say p ph!"let"
  if let some ls := letAdjective c o then ls else
  if let some o' := adjectiveObjects c o then [l ++ o'] else
  match o with
  | .mt ts :: x :: _ =>
    if x.isIn [w!"a", w!"an", w!"the"] then [l ++ [.mt ts] ++ say p ph!"be" ++ o.drop 1]
    else if x.key == w!"be" then
      match o.drop 2 with
      | [.wd a _] => (match adjectiveNoun (introduces c ts) a with
        | some np => if (introduces c ts).isEmpty || c.meant [ts] (introduces c ts) then [l ++ o] else [l ++ o.take 2 ++ say p np]
        | none => [l ++ o])
      | _ => [l ++ o]
    else [l ++ o]
  | _ => [l ++ o]

/-- `Let $1\le k\le n$ be integers.`: `Let $k,n$ be integers with $1\le k\le n$.` -/
def chainObject (c : Ctx) (o : Items) : Option Items := match o with
  | .mt ts :: .wd b _ :: np =>
    let rs := relsOf ts
    -- (`Let $\pi<x<y$ be real numbers.`)
    let consts := Grammar.chainConstants (np.map (·.key)) ((sidesOf ts).map fun s => single (formulaOf 0 s))
    let ls := (new c ts).filter (!consts.contains ·)
    let p := posOf o
    if b != w!"be" || rs.isEmpty || !rs.all isBound || ls.isEmpty || np.isEmpty || has [w!"with", w!"such", w!"and"] np then none else
    let one := np.head?.any (·.isIn [w!"a", w!"an"])
    if one != (ls.length == 1) then none else
    let toks := ((bodyOf ts).filter fun t => ls.contains (symKey t)).foldl (fun (acc : List PTok) t => if acc.any (·.tok == t.tok) then acc else acc ++ [t]) []
    if toks.length != ls.length then none else
    let list := (toks.map fun t => [t]).intersperse [⟨.msym 44, p, true⟩]
    -- (`Let $n>2$ be an integer that satisfies $k<n$ for all $k<n$.`: behind this range the bound would be a condition of the range, `objectCondition`)
    if has [w!"if", w!"iff", w!"whenever", w!"when", w!"unless", w!"provided", w!"where", w!"or"] np || (List.range np.length).any fun i =>
      [ph!"for all", ph!"for every", ph!"for each", ph!"for any", ph!"for some", ph!"for infinitely many"].any fun w => starts w (np.drop i) then none else
    some (say p ph!"let" ++ [fm p list.flatten] ++ say p ph!"be" ++ np ++ say p ph!"with" ++ [.mt ts])
  | _ => none

/-- The number of the parts between the relations of a formula that name a new letter: two of `a<b`, one of `a,b\ge1` and of `0<a<1`. -/
def newParts (c : Ctx) (ts : List PTok) : Nat :=
  let parts : List (List PTok) := (withTop 0 (bodyOf ts)).foldr (fun (t, top) acc => if top && isRelTok t.tok then [] :: acc else match acc with
    | p :: r => (t :: p) :: r
    | [] => [[t]]) [[]]
  (parts.filter fun p => !(new c (formulaOf 0 p)).isEmpty).length

/-- Whether a bound has a letter in force in front of a new one: `a<b` after `Let $a$ be a real number.` A noun behind several formulas (`$a<b$ and $c>0$ are integers`) says of `a` too what it
is. A form that introduces the new letters alone would lose this, and one in the singular (`let $a<b$ be an integer`) would say it of `a` alone. -/
def oldInFront (c : Ctx) (ts : List PTok) : Bool :=
  let rs := relsOf ts
  !rs.isEmpty && rs.all (fun r => isBound r || r == .cmd w!"ne" || r == .cmd w!"neq") && !(new c ts).isEmpty && match splitTop isRelTok (bodyOf ts) with
    | some ([t], _, _) => c.avoid.contains (symKey t) || c.given.contains (symKey t)
    | _ => false

/-- `Let $a<b+1$ and $c$ be integers.`: the noun counts for every letter that the list introduces, `Let $a,b,c$ be integers with $a<b+1$.` The relations are
between terms made of letters and numbers, whose letters are objects of the noun. Also `Let $a\equiv b\pmod5$ be integers.` -/
def listObject (c : Ctx) (o : Items) : Option Items := do
  let (subj, _, np) ← cut [ph!"be"] o
  let ms := subj.filterMap fun x => match x with | .mt ts => some ts | _ => none
  let conds := ms.filter isStatement
  -- (one formula: `$1\le k\le n$` belongs to `chainObject`)
  -- (`Let $a<b$ and $c>0$ be real numbers.`: the noun says nothing of an older number `a`)
  let real : Bool := np.map (·.key) == ph!"real numbers" || np.map (·.key) == [w!"reals"]
  if subj.any (fun x => !(x.isM || x.isIn [[44], w!"and"])) || conds.isEmpty || (!real && conds.any (oldInFront c)) ||
    (ms.length == 1 && !conds.any fun ts => newParts c ts > 1 && !(relsOf ts).all isBound) then none
  let isLetter (t : PTok) : Bool := match t.tok with | .mvar _ => true | .cmd n => isLetterCmd n | _ => false
  let plain (ts : List PTok) : Bool :=
    let b := bodyOf ts
    b.all (fun t => isLetter t || (match t.tok with
      | .mnum _ | .lbrace | .rbrace => true
      | .msym k => [43, 45, 42, 47, 94, 40, 41, 60, 62].contains k
      | .cmd n => isBound t.tok || [w!"cdot", w!"frac", w!"pmod", w!"ne", w!"neq", w!"mid", w!"nmid", w!"equiv", w!"subseteq", w!"subset", w!"subsetneq"].contains n
      | _ => false)) && !((b.zip (b.drop 1)).any fun (s, t) => isLetter s && t.tok == .msym 40)
  -- (`Let $x\in[0,1]$ and $y$ be real numbers.`: letters in a set that introduces none)
  let member (ts : List PTok) : Bool := match splitTop (· == .cmd w!"in") (bodyOf ts) with
    | some (l, _, r) => l.all (fun t => isLetter t || t.tok == .msym 44) && (new c (formulaOf 0 r)).isEmpty
    | none => false
  -- (each formula introduces something, and a name alone is a new one)
  if !conds.all (fun ts => (plain ts || member ts) && !(new c ts).isEmpty) || !(ms.filter (!isStatement ·)).all (fun ts => ((singles ts).getD []).any (!c.avoid.contains ·) &&
    ((singles ts).getD []).all (!c.avoid.contains ·)) then none
  if np.isEmpty || np.head?.any (·.isIn [w!"a", w!"an"]) || has [w!"with", w!"such", w!"and", w!"if", w!"iff", w!"whenever", w!"when", w!"unless", w!"provided", w!"where",
      w!"or", w!"for"] np then none
  let ls := (ms.flatMap (new c)).eraseDups
  let toks := ((ms.flatMap bodyOf).filter fun t => ls.contains (symKey t)).foldl (fun (acc : List PTok) t => if acc.any (·.tok == t.tok) then acc else acc ++ [t]) []
  if toks.length != ls.length || ls.any [w!"e", w!"\\pi"].contains then none
  let p := posOf o
  let list := (toks.map fun t => [t]).intersperse [⟨.msym 44, p, true⟩]
  some (say p ph!"let" ++ [fm p list.flatten] ++ say p ph!"be" ++ np ++ say p ph!"with" ++ ((conds.map fun ts => [Item.mt ts]).intersperse (say p ph!"and")).flatten)

/-- `Let $a\ge1$ and $b\ge1$ be integers.`: a sentence for each. Not of `$a\le b\le c$`, whose letters are all integers (`listObject`). -/
def boundedObjects (c : Ctx) (o : Items) : Option (List Items) := do
  let (subj, _, np) ← cut [ph!"be"] o
  let ms := subj.filterMap fun x => match x with | .mt ts => some ts | _ => none
  if ms.length < 2 || subj.any (fun x => !(x.isM || x.isIn [[44], w!"and"])) || ms.any (oldInFront c) ||
    !ms.all (fun ts => isStatement ts && !(introduces c ts).isEmpty && newParts c ts < 2) then none
  let np1 ← singularNP np
  if !eachAdjective np || has [w!"with", w!"such", w!"and"] np then none
  let p := posOf o
  some (ms.map fun ts => say p ph!"let" ++ [.mt ts] ++ say p ph!"be" ++ np1)

/-- `Given an integer $n\ge1$, let $m_n$ be the smallest …`: the name `m_n` says that there is one for each `n`, `For an integer $n\ge1$, let $m_n$ be …`. -/
def givenFamily (toks : List PTok) : List PTok := match items toks with
  | .wd g t :: r => if g != w!"given" then toks else match cut [ph!", let"] r with
    | some (np, _, .mt x :: .wd b _ :: .wd a _ :: d) =>
      let below : Option PTok := match bodyOf x with
        | [_, u, i] | [_, u, _, i, _] => if u.tok == .msym 95 then some i else none
        | _ => none
      let described : Bool := b == w!"be" && a == w!"the" && (d.head?.any (·.isIn Grammar.superlatives) || starts ph!"number of" d)
      if described && below.any (fun i => lettersIn np == lettersGo 2 [i]) then { t with tok := .word w!"For" } :: toks.drop 1 else toks
    | _ => toks
  | _ => toks

/-- `the smallest integer $k$ with $k>3$, and $k^2\ne25$`: without the comma, where the last condition speaks of the letter `k` of the description. -/
def conditionCommas : Items → Items → Items
  | before, [] => before
  | before, i :: r =>
    let goesOn : Bool := i.key == [44] && (match r with
      | .wd w _ :: r' => w == w!"and" && (describedIn before).any fun (k, own) => own && speaksOf k r'
      | _ => false)
    conditionCommas (if goesOn then before else before ++ [i]) r

/-- `Let $m$ be the smallest positive integer with $m^2>10$.`: the letter `m` that the sentence introduces stands for the integers in the condition that they
are chosen by. In one form, `the smallest positive integer such that $m^2>10$` (for `with $φ$`, `satisfying $φ$`, `that satisfies $φ$` and `whose square is …`),
which the definition reads (`Compile.descDef`). A phrase with a letter of its own, `the smallest positive integer $n$ with $n^2>10$`, stays as it is, but for
`that satisfies $φ$`, `whose square is …` and a formula in place of a noun (`the smallest $t\in[1,2]$ with $t^2\ge2$`). So does `$x$ is the only real number
with $x^3=2$`, which defines nothing, other than behind `where`. -/
def described (toks : List PTok) : List PTok :=
  let toks := givenFamily toks
  -- `defines`: behind `where`
  let rec go : Nat → Bool → Option Item → Option Item → Items → Items
    | 0, _, _, _, is => is
    | _ + 1, _, _, _, [] => []
    | f + 1, defines, letter, last, i :: is =>
      let defines : Bool := i.isIn [w!"where"] || (defines && !i.isIn [[44], [59], w!"then", w!"that"])
      let letter := if i.isM then some i else letter
      let opens : Bool := last.any fun l => l.isM || l.isIn [w!"be", w!"denote", w!"denotes", w!"is", w!"as", w!"for"]
      let states : Bool := !defines && last.any (·.key == w!"is") && is.head?.any (·.isIn [w!"only", w!"unique"])
      if states || !(opens && i.isIn [w!"the"] && is.head?.any (·.isIn Grammar.superlatives)) then i :: go f defines letter (some i) is else
      match cut [ph!"such that", ph!"so that", ph!"for which", ph!"with", ph!"satisfying", ph!"that satisfies", ph!"whose", [[44]], ph!"and let"] is with
      | none => i :: is
      | some (np, w, r) =>
        -- (the letter of the phrase itself: a formula behind the noun, or in its place)
        let own : Option Item := (np.zip (np.drop 1)).findSome? fun (a, b) => if b.isM && !a.isIn Grammar.complementWords then some b else none
        let alone : Bool := np.length == 2 && own.isSome
        let rest := go f false letter none r
        let p := posOf r
        let such := i :: np ++ say p ph!"such that"
        -- (`with $n=k^2$ for some integer $k$ and $n>5$`)
        let ranged : Bool := (cut [ph!"for some"] r).isSome && r.head?.any fun x => match x with | .mt ts => isStatement ts | _ => false
        if (w == ph!"with" || w == ph!"satisfying") && own.isSome && !alone && !ranged then i :: np ++ say p w ++ rest
        else if w == ph!"with" || w == ph!"satisfying" || w == ph!"that satisfies" then
          if r.head?.any fun x => match x with | .mt ts => isStatement ts | _ => false then such ++ rest else i :: np ++ say p w ++ rest
        else if w == ph!"so that" then such ++ rest
        else if w == ph!"whose" then
          match (match own with | some (.mt ts) => if (singles ts).any (·.length == 1) then own else none | some _ => none | none => letter),
              cut [ph!"is", ph!"are"] r with
          | some x, some (q, v, b) => if q.isEmpty || q.any (·.isM) then i :: np ++ say p w ++ rest else such ++ say p ph!"the" ++ q ++ say p ph!"of" ++ [x] ++ say p v ++ b
          | _, _ => i :: np ++ say p w ++ rest
        else i :: np ++ say p w ++ rest
  let body := sentenceBody toks
  let is := items body
  let is0 := if has [w!"and"] is then conditionCommas [] is else is
  if !has Grammar.superlatives is && is0 == is then toks else
  let is' := go (is0.length + 1) false none none is0
  if is' == is then toks else flat is' ++ toks.drop body.length

/-- `Let $m$ be the smallest integer $x$ such that $x>1$, and $x$ is even.`: the statement behind the comma names the letter of the description, which nothing
else can name, so it goes on with the condition. The same words without the commas, `… such that $x>1$ and $x$ is even`; also `$A$, $B$, or $C$`. A
condition with both `and` and `or` stays as it is. -/
def joinedConditions (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  if !has [[44]] is || !has [w!"such", w!"with", w!"satisfying", w!"which"] is then toks else
  let found : Option Items := (List.range is.length).findSome? fun i => do
    let r ← after [ph!"such that", ph!"with", ph!"satisfying", ph!"for which"] (is.drop i)
    let front := flat (is.take i)
    let np ← (Grammar.lastIntroduced false front none).map items
    let own ← (np.zip (np.drop 1)).findSome? fun (a, b) => match b with
      | .mt ts => if a.isIn Grammar.complementWords then none else some ((singles ts).getD (introNames ts))
      | _ => none
    if own.isEmpty || !Grammar.restricts front (flat r) then none
    let parts : List Items := r.foldr (fun x acc => if x.key == [44] then [] :: acc else match acc with | p :: ps => (x :: p) :: ps | [] => [[x]]) [[]]
    let opens (q : Items) : Bool := q.head?.any (·.isIn [w!"for", w!"if", w!"whenever", w!"when", w!"unless", w!"given", w!"we", w!"let", w!"so", w!"hence", w!"thus", w!"then"])
    let first ← parts.head?
    if !startsClause first || opens first then none
    let join (q : Items) : Codes × Items := match q with
      | i :: r => if i.isIn [w!"and", w!"or"] then (i.key, r) else ([], q)
      | [] => ([], [])
    let more := (parts.drop 1).map join |>.takeWhile fun (_, q) => startsClause q && !opens q && (lettersIn q).any own.contains
    if more.isEmpty then none
    let words := first ++ more.flatMap (·.2)
    let ops := (more.map (·.1)).filter (!·.isEmpty)
    let op : Codes := if ops.contains w!"or" then w!"or" else w!"and"
    if ops.any (· != op) || has [if op == w!"or" then w!"and" else w!"or"] words then none
    let rest := (parts.drop (more.length + 1)).flatMap fun q => say (posOf q) [[44]] ++ q
    some (is.take (is.length - r.length) ++ first ++ (more.flatMap fun (_, q) => say (posOf q) [op] ++ q) ++ rest)
  match found with
  | some is' => flat is' ++ toks.drop body.length
  | none => toks

/-- `Every divisor of a positive integer $n$ less than $n$ is …`: no integer `n` is less than `n`, so the words are about the divisor, `every divisor $d<n$ of a
positive integer $n$`. `held`: the letters that stand for something already. -/
def boundOfOuter (held : List Codes) (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  let than : List (List Codes × Nat) := [(ph!"less than", 60), (ph!"smaller than", 60), (ph!"greater than", 62), (ph!"larger than", 62)]
  let found : Option Items := (List.range is.length).findSome? fun k => do
    let q ← is[k]?
    if !q.isIn [w!"every", w!"each", w!"any"] || !(k == 0 || (is[k - 1]?).any (·.isIn [[44], w!"then", w!"that", w!"hence", w!"so", w!"thus"])) then none
    let (noun, _, r) ← cut [ph!"of a", ph!"of an"] (is.drop (k + 1))
    let words := r.takeWhile (!·.isM)
    let .mt ts :: r1 := r.drop words.length | none
    if noun.isEmpty || noun.length > 4 || words.isEmpty || words.length > 4 || (noun ++ words).any (fun i => i.isM || i.isIn (verbWords ++ goesOn ++ [[44]])) then none
    let n ← single ts
    let r2 := (after [ph!"that is", ph!"which is"] r1).getD r1
    let (w, s) ← than.find? fun w => starts w.1 r2
    let .mt us :: r3 := r2.drop w.length | none
    if single us != some n || held.contains n then none
    let used := held ++ lettersIn is
    let d ← ([w!"d", w!"k", w!"j", w!"m", w!"a", w!"b"] : List Codes).find? (!used.contains ·)
    let p := q.pos
    some (is.take (k + 1 + noun.length) ++ [fm p ((d.map fun c => ⟨.mvar c, p, true⟩) ++ ⟨.msym s, p, true⟩ :: bodyOf ts)] ++
      ((is.drop (k + 1 + noun.length)).take (3 + words.length)) ++ r3)
  match found with
  | some is' => flat is' ++ toks.drop body.length
  | none => toks

/-! ### Conditions on the letters of a form

`Let $x$ be a real number of the form $n^2$ with $n>2$.`: the letter `n` is bound in the form and nowhere else, so what stands behind the form and names it
belongs to the form. The formula of the form takes these statements with it (`carried`): wherever `of the form $n^2$` is read, they are read with it
(`Compile.ofFormBody`). -/

/-- A token of a statement that the formula of a form takes with it: for all other readers of the formula neither a sign nor a letter. -/
def carried (t : PTok) : Option PTok :=
  let code : Option Codes := match t.tok with
    | .mvar c => some [1, c]
    | .mnum k => some [2, k]
    | .msym c => some [3, c]
    | .cmd n => some (4 :: n)
    | .csym c => some [5, c]
    | .lbrace => some [6]
    | .rbrace => some [7]
    | .word w => some (8 :: w)
    | .punct c => some [9, c]
    | _ => none
  code.map fun c => ⟨.cmd (w!"@%" ++ c), t.pos, true⟩

/-- The token that `carried` has made the command `n` of. -/
def uncarried (n : Codes) : Option Tok := if n.take 2 != w!"@%" then none else match n.drop 2 with
  | [1, c] => some (.mvar c)
  | [2, k] => some (.mnum k)
  | [3, c] => some (.msym c)
  | 4 :: m => some (.cmd m)
  | [5, c] => some (.csym c)
  | [6] => some .lbrace
  | [7] => some .rbrace
  | 8 :: w => some (.word w)
  | [9, c] => some (.punct c)
  | _ => none

/-- The words for a kind of number: `odd integer`, `positive real number`, `prime`. Those of the first list alone do not say what kind it is. -/
def formSigns : List Codes := [w!"positive", w!"negative", w!"nonnegative", w!"nonpositive", w!"nonzero"]
def formKinds : List Codes := [w!"integer", w!"integers", w!"number", w!"numbers", w!"prime", w!"primes", w!"composite", w!"odd", w!"even", w!"natural", w!"real",
  w!"rational", w!"irrational"]

/-- Nouns whose objects are no numbers: a form is not read of them. -/
def formObjects : List Codes := [w!"function", w!"functions", w!"map", w!"maps", w!"polynomial", w!"polynomials", w!"matrix", w!"matrices", w!"group", w!"groups",
  w!"subgroup", w!"subgroups", w!"set", w!"sets", w!"subset", w!"subsets", w!"interval", w!"intervals", w!"space", w!"spaces", w!"operator", w!"operators", w!"vector",
  w!"vectors", w!"sequence", w!"sequences", w!"measure", w!"measures", w!"ring", w!"rings", w!"ideal", w!"ideals", w!"graph", w!"graphs"]

/-- The words for a kind of number at the head of the pieces, `nonnegative` also for `non-negative` and `real number` for `real` alone, and what follows them. -/
def formKindAt : Nat → Items → List Codes × Items
  | 0, is => ([], is)
  | f + 1, is =>
    let (ws, r) : List Codes × Items := match is with
      | .wd a _ :: .ot h :: .wd b _ :: _ => if a == w!"non" && h.tok == .punct 45 && formSigns.contains (a ++ b) then ([a ++ b], is.drop 3) else
        if (formSigns ++ formKinds).contains a then ([a], is.drop 1) else ([], is)
      | .wd a _ :: _ => if (formSigns ++ formKinds).contains a then ([a], is.drop 1) else ([], is)
      | _ => ([], is)
    if ws.isEmpty then ([], is) else
    let (more, r) := formKindAt f r
    (if more.isEmpty && ws.any [w!"real", w!"natural", w!"rational"].contains then ws ++ [w!"number"] else ws ++ more, r)

/-- `$a,b\in D$`: `$a\in D$` and `$b\in D$`. -/
def eachOwn (ts : List PTok) : List (List PTok) := match introOf ts, splitTop isRelTok (bodyOf ts) with
  | some (x :: y :: more, _, _), some (_, e, d) => (x :: y :: more).map (· ++ e :: d)
  | _, _ => [bodyOf ts]

/-- The first of the pieces up to one that is no formula, `,` or `and`: `$a$, $b$ and $c$`. -/
def formulasAt : Nat → Items → List (List PTok) × Items
  | 0, is => ([], is)
  | f + 1, is => match is with
    | .mt ts :: r =>
      let (more, r') := match r with
        | .ot c :: .wd a _ :: .mt u :: r' => if c.tok == .punct 44 && a == w!"and" then formulasAt f (.mt u :: r') else ([], r)
        | .ot c :: .mt u :: r' => if c.tok == .punct 44 then formulasAt f (.mt u :: r') else ([], r)
        | .wd a _ :: .mt u :: r' => if a == w!"and" then formulasAt f (.mt u :: r') else ([], r)
        | _ => ([], r)
      (ts :: more, r')
    | _ => ([], is)

/-- The words of a bound behind a noun, each with its sign. -/
def boundWords : List (List Codes × Tok) := [(ph!"greater than or equal to", .cmd w!"ge"), (ph!"less than or equal to", .cmd w!"le"), (ph!"greater than", .msym 62),
  (ph!"larger than", .msym 62), (ph!"less than", .msym 60), (ph!"smaller than", .msym 60), (ph!"at least", .cmd w!"ge"), (ph!"at most", .cmd w!"le")]

/-- What the pieces say at their head of the letters `own` of a form, each statement by itself, and what follows it: `$n>2$`, `$a,b\in\mathbb{Z}$`, `integers
$a$ and $b$`, `an odd integer $n>2$`, `$a$ and $b$ are integers`, `$n$ an integer greater than $2$`, `$n$ odd`. A letter with words is written before them. -/
def saidOfForm (own : List Codes) (is : Items) : Option (List (List PTok) × Items) := do
  let p := posOf is
  let names (ts : List PTok) : List PTok := ((bodyOf ts).filter fun t => own.contains (symKey t)).foldl (fun acc t => if acc.any (·.tok == t.tok) then acc else acc ++ [t]) []
  let withKind (vs : List PTok) (ws : List Codes) : List (List PTok) := vs.map fun v => v :: ws.map (W p)
  let bounds (vs : List PTok) (r : Items) : List (List PTok) × Items := match boundWords.findSome? fun (ws, s) => (after [ws] r).bind fun r => match r with
      | .mt x :: r => if isStatement x then none else some (s, bodyOf x, r)
      | _ => none with
    | some (s, x, r) => (vs.map fun v => v :: ⟨s, p, true⟩ :: x, r)
    | none => ([], r)
  let r := (after [ph!"some", ph!"an", ph!"a", ph!"two"] is).getD is
  let (ws, r) := formKindAt (r.length + 1) r
  if !ws.isEmpty then
    -- (`integers $a$ and $b>0$`: up to the first formula that is about no letter of the form)
    let (ms, _) := formulasAt (r.length + 1) r
    let ms := ms.takeWhile fun ts => !(names ts).isEmpty && (isStatement ts || (singles ts).any (·.all own.contains))
    if ms.isEmpty then none
    let vs := (ms.flatMap names).foldl (fun acc t => if acc.any (·.tok == t.tok) then acc else acc ++ [t]) []
    -- (the pieces behind the last of them)
    let rec behind : Nat → Items → Items
      | 0, r => r
      | n + 1, r => behind n ((r.dropWhile (!·.isM)).drop 1)
    some (withKind vs ws ++ (ms.filter isStatement).flatMap eachOwn, behind ms.length r)
  else
    let .mt ts :: r1 := is | none
    if isStatement ts then
      if (names ts).isEmpty then none else
      -- (`where $n>2$ is an integer`)
      let left := match splitTop isRelTok (bodyOf ts) with | some (l, _, _) => l.filter fun t => own.contains (symKey t) | none => []
      let vs := if left.isEmpty && (names ts).length == 1 then names ts else left
      let (ws, r) := match after [ph!"is", ph!"are"] r1 with
        | some r => formKindAt (r.length + 1) ((after [ph!"both", ph!"an", ph!"a"] r).getD r)
        | none => ([], r1)
      if ws.isEmpty || vs.isEmpty then some (eachOwn ts, r1) else some (withKind vs ws ++ eachOwn ts, r)
    else
      let (ms, r) := formulasAt (is.length + 1) is
      let vs := ms.flatMap names
      if !ms.all (fun ts => (singles ts).any (·.all own.contains)) then none
      let r := (after [ph!"are", ph!"is"] r).getD r
      let r := (after [ph!"both", ph!"an", ph!"a"] r).getD r
      let (ws, r) := formKindAt (r.length + 1) r
      if ws.isEmpty then none
      let (bs, r) := bounds vs r
      some (withKind vs ws ++ bs, r)

/-- All that the pieces say of the letters `own` of a form, the statements between them that are about other letters (`$x<50$`), and what follows. -/
def allOfForm (own : List Codes) : Nat → Items → List (List PTok) → Items → Option (List (List PTok) × Items × Items)
  | 0, _, _, _ => none
  | f + 1, is, acc, other => match saidOfForm own is with
    | some (cs, r) =>
      let next := after [ph!", and", ph!", where", ph!", with", ph!",", ph!"and", ph!"with", ph!"where", ph!"such that", ph!"satisfying"] r
      match next.bind fun r' => allOfForm own f r' (acc ++ cs) other with
      | some found => some found
      | none => some (acc ++ cs, other, r)
    | none => match is with
      | .mt ts :: r => if !isStatement ts || (letters ts).any own.contains then none else
        (after [ph!", and", ph!",", ph!"and"] r).bind fun r' => allOfForm own f r' acc (other ++ [.mt ts])
      | _ => none

/-- The tokens of a formula that stand in an exponent. -/
def exponentsOf : Nat → List PTok → List PTok
  | 0, _ => []
  | _, [] => []
  | f + 1, t :: r => if t.tok != .msym 94 then exponentsOf f r else match takeGroup r with
    | some (g, r) => g ++ exponentsOf f r
    | none => []

/-- Whether one of the statements `cs` says what kind of object the letter `v` is: `$v$ an integer`, `$v\in D$`. -/
def typedOfForm (cs : List (List PTok)) (v : Codes) : Bool := cs.any fun c =>
  (c.head?.any (symKey · == v) && c.any fun t => match t.tok with | .word w => formKinds.contains w | _ => false) ||
    (match introOf (formulaOf 0 c) with | some ([x], 1, _) => letters (formulaOf 0 x) == [v] | _ => false)

/-- A claim about any object, `Every complex number is of the form $a+bi$ with $a,b\in\mathbb{R}$`, whose letters all have their kind: `there are $a,b$ with …`
reads it (`writtenStep`), of numbers and of other objects. So it reads one about complex numbers or vectors, where a bound alone is one of a real number
(`$re^{it}$ with $r\ge0$ and $t\in\mathbb{R}$`). `front`: the pieces before the form, `r`: those behind the link. -/
def writtenOfForm (own : List Codes) (front r : Items) (cs : List (List PTok)) : Bool :=
  let ms := r.takeWhile fun x => x.isM || x.isIn [[44], w!"and"]
  let np := (after [ph!"are", ph!"is"] (r.drop ms.length)).getD (r.drop ms.length)
  front.getLast?.any (·.isIn [w!"is"]) &&
    !has [w!"suppose", w!"assume", w!"if", w!"let", w!"such", w!"whenever", w!"when", w!"no", w!"some", w!"there", w!"not", w!"one", w!"that"] front &&
    (if ms.isEmpty then !has [w!"are", w!"is", w!"if"] r else !np.any (·.isM)) &&
    -- (`i` is the imaginary unit and `e` Euler's number, unless the words are about them)
    let named (v : Codes) : Bool := cs.any fun c => c.any fun t => symKey t == v
    let unit (v : Codes) : Bool := (v == w!"i" || v == w!"e") && !named v
    let real : Bool := own.any (fun v => v == w!"i" && unit v) || has [w!"complex", w!"vector", w!"vectors", w!"matrix", w!"matrices"] front
    own.all fun v => unit v || (if real then named v else typedOfForm cs v)

/-- What keeps the statements `cs` about the letters `own` of the form `e` from being read. A bound alone does not say what kind of number a letter is, but for the
letters that integers have by custom; in an exponent such a letter is a natural number, unless the bound looks below `0`. -/
def formUnclear (own : List Codes) (e : List PTok) (cs : List (List PTok)) : Option Codes :=
  let isWords (c : List PTok) : Bool := c.any fun t => match t.tok with | .word _ => true | _ => false
  let parsed (c : List PTok) : Bool := isWords c || ((Math.simplify (c.length + 1) c).bind Grammar.readFormula).isSome
  if !cs.all fun c => parsed c && c.all fun t => (carried t).isSome then
    some w!"a condition on the letters of the form is not read: write the form as an equation (such that $x=n^2$ for some integer $n>2$)"
  else
  let up := lettersGo (e.length + 1) (exponentsOf (e.length + 1) e)
  own.findSome? fun v =>
    let mine := cs.filter fun c => c.any fun t => symKey t == v
    let typed : Bool := mine.any fun c => (c.head?.any (symKey · == v) && c.any fun t => match t.tok with | .word w => formKinds.contains w | _ => false) ||
      (match introOf (formulaOf 0 c) with | some ([x], 1, _) => letters (formulaOf 0 x) == [v] | _ => false)
    let below : Bool := up.contains v && mine.any fun c => c.any fun t => t.tok == .msym 45 || t.tok == .msym 124 || t.tok == .cmd w!"pm" || t.tok == .cmd w!"lvert"
    if mine.isEmpty || typed || (Math.isIndexLetter v && !below) then none else
      some (w!"the words behind the form do not say what kind of number $" ++ v ++ w!"$ is: say it there (with an integer $" ++ v ++ w!"$ such that …, with $" ++ v ++
        w!"\\in[0,1]$)")

/-- The statements behind the formula of a form that name its letters, in the formula. The second value is the finding where such words are not read: without
them the sentence would say something else. `held`: the letters that stand for something already. -/
def formConditions (held : Codes → Bool) (toks : List PTok) : List PTok × Option Codes :=
  let body := sentenceBody toks
  let is := items body
  if !has [w!"form"] is then (toks, none) else
  let links : List (List Codes) := [ph!", with", ph!", where", ph!", for some", ph!", such that", ph!"with", ph!"where", ph!"for some", ph!"such that", ph!"satisfying", ph!","]
  let rec go : Nat → Items → Items → Items × Option Codes
    | 0, b, is => (b ++ is, none)
    | f + 1, b, is => match cut [ph!"of the form"] is with
      | none => (b ++ is, none)
      | some (a, _, .mt e :: r) =>
        let b := b ++ is.take (a.length + 3)
        let own := (letters e).filter fun v => v.length == 1 && !held v
        let plain := go f (b ++ [.mt e]) r
        -- (`is of the form $6k\pm1$ with $k\ge1$`: `there is $k\ge1$ with …`, an equation for each sign, `writtenStep`)
        if a.getLast?.any (·.isIn [w!"is"]) && (isStatement e || e.any fun t => t.tok == .cmd w!"pm" || t.tok == .cmd w!"mp") then plain else
        -- (`Let $f$ be a function of the form $ax+b$ with $a>0$.`)
        if (a.filter (!·.isM)).getLast?.any (·.isIn formObjects) then
          (b ++ .mt e :: r, some w!"a form is read of numbers alone (a real number of the form $n^2$): say with an equation what a function, a matrix or a group is (such that $f(x)=ax+b$ for every real number $x$)") else
        match (links.find? (starts · r)).map fun w => (w, r.drop w.length) with
        | none => plain
        | some (w, r1) => if own.isEmpty then plain else match allOfForm own (r1.length + 1) r1 [] [] with
          | none =>
            let here := r1.takeWhile fun i => !i.isIn [[44], [59], w!"then"]
            if w != ph!"," && (lettersIn here).any own.contains then
              (b ++ .mt e :: r, some (w!"what the words behind the form say of its letter $" ++ (((lettersIn here).find? own.contains).getD []) ++
                w!"$ is not read: write the form as an equation (such that $x=n^2$ for some integer $n>2$)"))
            else plain
          | some (cs, other, r2) =>
            if writtenOfForm own (b.dropLast.dropLast.dropLast) r1 cs then plain else
            let p := posOf (.mt e :: r)
            let or_ : Bool := r2.head?.any (·.isIn [w!"or"])
            match (if or_ then some w!"a condition on the letters of the form with `or` is not read: write the form as an equation (such that $x=n^2$ for some integer $n$ with …)"
                else formUnclear own (bodyOf e) cs) with
            | some msg => (b ++ .mt e :: r, some msg)
            | none =>
              let e' : Item := fm p (bodyOf e ++ (cs.flatMap fun c => ⟨.punct 44, p, true⟩ :: c).filterMap carried)
              -- (`with $n>2$ and $x<50$`: the statement about `x` behind `with`, but in a claim, `$x$ is of the form …`)
              let claim : Bool := a.getLast?.any (·.isIn [w!"is", w!"are", w!"be"])
              let r3 : Items := match other, r2 with
                | [], .wd w _ :: .mt ts :: r' => if w == w!"and" && isStatement ts && !claim then say p ph!"with" ++ .mt ts :: r' else r2
                | [], _ => r2
                | _, _ => say p (if claim then ph!"and" else ph!"with") ++ ((other.map fun x => [x]).intersperse (say p ph!"and")).flatten ++ r2
              go f (b ++ [e']) r3
      | some (a, _, r) => go f (b ++ is.take (a.length + 3)) r
  let (is', issue) := go (is.length + 1) [] is
  if is' == is then (toks, issue) else (flat is' ++ toks.drop body.length, issue)

/-! ### Relative clauses behind a definition

`Set $y\coloneqq x+1$, which is negative.` says of `y` what `so $y$ is negative` says: the clause is a statement about the object that the sentence defines.
So it is behind words that say which object they introduce, `Let $y$ be the square of $x$, which is negative.`: no condition can change which one it is. -/

/-- Whether the words behind `be` say which object it is: `the square of $x$`, `its derivative`, `a function given by $f(x)=x^2$`, `$x^2$`. Not `the boundary of a
cell of $K$`. -/
def determinedBy (np : Items) : Bool :=
  let np := dropCommaEnd np
  (np.head?.any (·.isIn [w!"the", w!"its", w!"their"]) && !Grammar.unnamedInside (flat np)) || (match np with | [.mt _] => true | _ => false) ||
    (match cutLast [ph!"given by", ph!"defined by", ph!"equal to"] np with
    | some (_, _, .mt _ :: _) => true
    | _ => false)

/-- The object that the last phrase of `a` introduces, and the words that say what it is: `$S$` and `the set of …` in `let $S$ be the set of …`, `let $S$
denote the set of …` and `denote by $S$ the set of …`. -/
def describedAtEnd (a : Items) : Option (Item × Items) := do
  let (pre, v, np) ← cutLast [ph!"be", ph!"denote", ph!"denotes"] a
  let (x, np) ← match np with
    | .wd b _ :: .mt ts :: np' => if b == w!"by" && v == ph!"denote" then some (Item.mt ts, np') else (pre.getLast?).map (·, np)
    | _ => (pre.getLast?).map (·, np)
  let .mt ts := x | none
  let x ← match mapName ts with
    | some f => some (fm x.pos f)
    | none => if isStatement ts || (bodyOf ts).isEmpty then none else some (Item.mt ts)
  if np.isEmpty then none else some (x, np)

/-- The object that a formula defines, `$y$` in `$y\coloneqq x+1$` and `$f$` in `$f(x)\coloneqq x^2$`; of the terms of a sequence `$a_n$`, and then `$(a_n)$`.
With `eq` also in a definition with `=`. -/
def namesDefined (eq : Bool) (ts : List PTok) : List (List PTok) :=
  let b := bodyOf ts
  let p := (ts.head?.map (·.pos)).getD 0
  if (splitTop (· == .msym 44) b).isSome then [] else
  match splitTop isRelTok b with
  | some (l, s, _) =>
    if !(isDefSign s || (eq && s.tok == .msym 61)) then [] else
    match defHead l with
    | some h => if h.args.isEmpty && h.sub.any fun t => !(symKey t).isEmpty then [h.name, [⟨.msym 40, p, true⟩] ++ h.name ++ [⟨.msym 41, p, true⟩]] else [h.name]
    | none => []
  | none => []

/-- The objects that the definitions at the end of `a` introduce, in the order of the text (`set $y\coloneqq x+1$ and $z\coloneqq x+2$`); a range may stand behind the
last one (`for all $x\in A$`). Where that is a term of a sequence, the second list has the sequence, `$(a_n)$`. -/
def definedAtEnd (a : Items) : List (List Item) :=
  let a : Items := match cutLast [ph!"for"] a with
    | some (b, _, range) => if b.getLast?.any (·.isM) && range.any (·.isM) then b else a
    | none => a
  let run : Items := (a.reverse.takeWhile fun i => i.isM || i.isIn [w!"and", [44]]).reverse
  let eq := (a.take (a.length - run.length)).getLast?.any (·.isIn [w!"let", w!"set", w!"put", w!"define", w!"by"])
  if !run.getLast?.any (·.isM) then [] else
  let names := run.filterMap fun i => match i with | .mt ts => some (namesDefined eq ts) | _ => none
  match names.reverse.takeWhile (!·.isEmpty) with
  | last :: others => last.map fun n => ((others.reverse.filterMap (·.head?)) ++ [n]).map (fm (posOf a))
  | [] => []

/-- What `which r` says of the objects `xs`, of the last of them with a verb in the singular: `hence, $y$ is negative`; `suppose that $y$ is negative` for `which
we assume to be negative`. `none`: the clause is no statement, `which is called …`. -/
def relativeSentence (xs : List Item) (r : Items) : Option Items := do
  let p := posOf r
  let x ← xs.getLast?
  let all : Items := match xs.reverse with
    | last :: y :: more => ((more.reverse.map fun z => [z]).map (· ++ say p [[44]])).flatten ++ [y] ++ say p ph!"and" ++ [last]
    | _ => xs
  match after [ph!"we assume to be", ph!"we suppose to be", ph!"is assumed to be", ph!"is supposed to be"] r with
  | some np => if np.isEmpty then none else some (say p ph!"suppose that" ++ [x] ++ say p ph!"is" ++ np)
  | none =>
    let verbs := pluralVerbs ++ singularVerbs
    -- (`which, by Lemma 1, is negative`, `which clearly is negative`)
    let (lead, c) : Items × Items := match r with
      | i :: r' => if i.key == [44] then (let l := r'.takeWhile (·.key != [44]); (l, r'.drop (l.length + 1))) else
          (let l := r.takeWhile (!·.isIn verbs); (l, r.drop l.length))
      | [] => ([], [])
    let v ← c.head?
    if !v.isIn verbs || c.length < 2 && !v.isIn (verbForms.flatMap fun (s, q) => [s, q]) then none
    if (c.drop 1).head?.any (·.isIn [w!"called", w!"denoted", w!"said", w!"known", w!"named"]) then none
    let subj ← if v.isIn pluralVerbs then (if xs.length < 2 then none else some all) else some [x]
    some (say p [w!"hence", [44]] ++ (if lead.isEmpty then [] else lead ++ say p [[44]]) ++ subj ++ c)

/-- The pieces before the comma at their end, which may stand in a display. -/
def beforeComma (a : Items) : Option Items := match a.getLast? with
  | some i => if i.key == [44] then some a.dropLast else match i with
    | .mt ts => if (bodyOf ts).length > 0 && (match (ts.dropLast.filter fun t => t.tok matches .msym _ | .mvar _ | .mnum _ | .cmd _).getLast? with | some t => t.tok == .msym 44 | none => false)
        then some (a.dropLast ++ [tidy i]) else none
    | _ => none
  | none => none

/-- `Set $y\coloneqq x+1$, which is negative.`, `Let $S$ be the set of all primes $p$ with $p<9$, which is finite.`: the sentence without the clause, and what the
clause says. A definition behind the clause (`, and $z\coloneqq x+2$`) is a sentence of its own. -/
def relativeStep (is : Items) : Step :=
  let at_ (cut? : Option (Items × List Codes × Items)) : Step := match cut? with
    | none => []
    | some (a0, _, r) =>
      let a := (beforeComma a0).getD a0
      let described : List (List Item) := match (if (beforeComma a0).isSome then describedAtEnd a else none) with
        | some (x, np) => if determinedBy np then [[x]] else []
        | none => []
      let names := if described.isEmpty then definedAtEnd a else described
      let verb := a.takeWhile (!·.isM)
      let next (i : Nat) : Option Items := match after [ph!", and", ph!"and", ph!","] (r.drop i) with
        | some r' => (match r' with
          | .mt ts :: _ => if hasDef ts && !verb.isEmpty then some r' else none
          | _ => none)
        | none => none
      let (r, more) : Items × List Items := match (List.range r.length).findSome? fun i => (next i).map (i, ·) with
        | some (i, r') => (r.take i, [verb ++ r'])
        | none => (r, [])
      names.filterMap fun xs => (relativeSentence xs r).map fun s => [a, s] ++ more
  let first := cut [ph!"which"] is
  let last := cutLast [ph!"which"] is
  if !(is.head?.any fun i => i.isIn [w!"let", w!"set", w!"put", w!"define", w!"write", w!"denote", w!"we", w!"for", w!"consider", w!"now", w!"then", w!"finally", w!"next"]) then [] else
  at_ first ++ (if (first.map (·.1.length)) == (last.map (·.1.length)) then [] else at_ last)

/-- The finding about `Let $H$ be the center of $G$, which is trivial.`: the clause may be about `H` or about the `G` right before it. So may the words behind `whose` in
`Let $H$ be a subgroup of a group $G$ whose order is $4$.` -/
def unclearRelative (toks : List PTok) : Option Unclear := do
  let is := items (sentenceBody toks)
  let (a0, w, r) ← cutLast [ph!"which", ph!"whose"] is
  if let some (outer, inner) := (if w != ph!"whose" || !a0.getLast?.any (·.isM) then none else Grammar.twoOwners (flat a0.dropLast) (r.head?.map (·.key))) then
    return ⟨w!"the words behind `whose` can be about the " ++ outer ++ w!" or about the " ++ inner ++ w!": introduce the " ++ inner ++
      w!" in a sentence of its own, with these words if they are about it, and then the " ++ outer, [flat a0 ++ [period (posOf is)]]⟩
  let a ← beforeComma a0
  let (x, np) ← describedAtEnd a
  if !determinedBy np then none
  let .mt ts :: .wd c _ :: _ := np.reverse | none
  let ls := letters ts
  if !Grammar.complementWords.contains c || isStatement ts || ls.isEmpty || (lettersIn r).any ls.contains then none
  let says : List Items ← if w == ph!"whose" then some [] else (relativeSentence [x] r).map ([·])
  some ⟨w!"the clause behind the comma may be about the object that the sentence introduces, or about the last one in its description: give it a sentence of its own, with the letter ($H$ is …)",
    (a :: says).map fun is => flat is ++ [period (posOf is)]⟩

/-- The nouns of a type of which `0` or `1` may be an element. -/
def structureNouns : List Codes := [w!"field", w!"ring", w!"domain", w!"semiring", w!"semifield", w!"algebra", w!"lattice", w!"group", w!"monoid", w!"semigroup"]

/-- The condition behind the noun phrase of a type `k`, `a field $K$ with $1+1=0$`: the numerals of a formula that has numerals and letters for numbers alone are elements
of the type, and they say so, `$1_K+1_K=0_K$`. The text goes on, and what it introduces later may have such elements too. Not of a formula about elements (`$x^2=1$ for all
$x\in K$`): beside them a numeral is one. -/
def numeralsOfType (a cond : Items) : Items := Id.run do
  let .mt ts :: .wd b _ :: .wd art _ :: np := a | return cond
  let some k := single ts | return cond
  let head := (np.takeWhile fun i => match i with | .wd w _ => !goesOn.contains w | .ot t => t.tok == .punct 45 | _ => false).getLast?
  if b != w!"be" || !(art == w!"a" || art == w!"an") || !head.any (·.isIn structureNouns) then return cond
  let front := cond.takeWhile fun i => !i.isIn [w!"for", w!"where", w!"such", w!"with", w!"which", w!"if", w!"whenever"]
  let rest := cond.drop front.length
  let about : Bool := has [w!"element", w!"elements"] rest || rest.any fun i => match i with | .mt x => (bodyOf x).any (·.tok == .cmd w!"in") | _ => false
  let ranged : Bool := rest.isEmpty || has [w!"integer", w!"integers", w!"number", w!"numbers", w!"prime", w!"primes"] rest || rest.any fun i => match i with
    | .mt x => (relsOf x).any isBound
    | _ => false
  let sub : List PTok := ⟨.msym 95, posOf cond, true⟩ :: bodyOf ts
  let rec go : Nat → List PTok → List PTok
    | 0, ts => ts
    | _, [] => []
    | f + 1, t :: r => match t.tok with
      | .msym 94 => (match takeGroup r with
        | some (g, r') => t :: g ++ go f r'
        | none => t :: r)
      | .mnum _ => t :: sub ++ go f r
      | _ => t :: go f r
  let one (i : Item) : Item := match i with
    | .mt x => Id.run do
      let some (o, body, c) := openFormula x | return i
      let ls := letters x
      let inner : List PTok := body
      let toks : List Tok := inner.map (·.tok)
      let plain : Bool := (List.range toks.length).all fun j => match toks[j]? with
        | some (.mnum _) | some (.mvar _) | some .lbrace | some .rbrace => true
        | some (.msym s) => [43, 45, 40, 41, 61, 47, 94, 60, 62].contains s
        | some (.cmd n) => [w!"cdot", w!"times", w!"ne", w!"neq", w!"le", w!"leq", w!"ge", w!"geq"].contains n ||
            (n == w!"frac" && toks[j + 1]? == some .lbrace) || isLetterCmd n
        | _ => false
      let equation : Bool := (relsOf x).all fun r => [Tok.msym 61, .cmd w!"ne", .cmd w!"neq"].contains r
      if !isStatement x || !plain || ls.contains k then return i
      if !ls.isEmpty && (about || !ranged || !equation) then return i
      return .mt (o ++ go (body.length + 1) body ++ c.filter fun t => t.tok != .msym 46 || (o.head?.any fun t => t.tok matches .begin _))
    | _ => i
  return front.map one ++ rest

/-- An object with a clause about it: `Let $X$ be NP. Suppose that …`. -/
def objectCondition (o : Items) : Option (List Items) := do
  let (a, w, r) ← cut [ph!", such that", ph!"such that", ph!", satisfying", ph!"satisfying", ph!", with", ph!"with", ph!", for which", ph!"for which", ph!", which", ph!"which", ph!"that", ph!", where", ph!"where"] o
  if !has [w!"be"] a || !a.any (·.isM) then none
  let last := (w.getLast?).getD []
  -- (the condition of `the smallest positive integer with …` belongs to the description. Not `, which is …` and `, where …`)
  if !(w.head? == some [44] && [w!"which", w!"where"].contains last && w.length == 2) && Grammar.restricts (flat a) (flat r) then none
  -- (what a relative clause says of an object that its description determines is no condition: `relativeStep`)
  if (w == ph!", which" || w == ph!"which") && (match cut [ph!"be"] a with | some (_, _, np) => determinedBy np | none => false) then none
  let p := posOf r
  -- (`such that, for every $u\in X$, …`)
  let r := match r with | i :: r' => if last == w!"that" && i.key == [44] then r' else r | [] => r
  -- (`Let $n>2$ be an integer that divides $m$ for all $m\in A$.`: the clause is about `$n$`)
  let bare (ts : List PTok) : Item := match if isStatement ts then headLetters ts else [] with
    | [v] => (match (bodyOf ts).find? fun t => symKey t == v with | some t => fm p [t] | none => .mt ts)
    | _ => .mt ts
  let subj? : Option Item := match a with | .mt ts :: .wd b _ :: _ => if b == w!"be" then some (match mapName ts with | some f => fm p f | none => bare ts) else none | _ => none
  -- (`$f$ and $g$ be functions that are continuous and positive on $[0,1]$`: each of them is, where the phrase has no other noun)
  let several? : Option Items := match cut [ph!"be"] a with
    | some (l, _, np) =>
      if l.length > 1 && r.head?.any (·.isIn [w!"are", w!"have"]) && !np.isEmpty && !np.any (·.isM) && !has Grammar.complementWords np &&
          l.all fun i => match i with | .mt ts => (singles ts).any (·.length == 1) | i => i.isIn [[44], w!"and"] then some l else none
    | none => none
  let cond ← if w == ph!"such that" || w == ph!", such that" || w == ph!"for which" || w == ph!", for which" || last == w!"where" then some r
    else if last == w!"which" || last == w!"that" then
      (if r.head?.any (·.isIn verbWords) then (subj?.map (· :: r)).orElse fun _ => several?.map (· ++ r) else none)
    else (match r with | .mt ts :: _ => if isStatement ts then some r else none | _ => none)
  -- (`such that for every real number $x$, $φ$`: the clause is behind the comma)
  let behind : Bool := match cond with
    | .wd q _ :: r => q == w!"for" && (let np := r.takeWhile (·.key != [44]); np.any (·.isM) && startsClause (r.drop (np.length + 1)))
    | _ => false
  if !(startsClause cond || behind) then none
  -- (`Let $X\subseteq A$ be such that …`: the formula says what `X` is)
  let a ← match a with
    | [.mt ts, .wd b _] => if b != w!"be" then some a else if isStatement ts || (mapName ts).isSome then some [.mt ts] else none
    | _ => if a.getLast?.any (·.key == w!"be") then none else some a
  -- (`Let $m>1$ be such that $m\in A$.`: the letter alone does not make an integer of `m`; the sentence is read as a whole or not at all)
  if (match a with | [.mt ts] => (boundOnly { avoid := [] } a).any (fun v => (headLetters ts).contains v && (clausesOf cond).any fun cl => (setSaid (lettersIn cl) v cl).isSome) | _ => false) then none
  some [say (posOf o) ph!"let" ++ a, say p ph!"suppose that" ++ numeralsOfType a cond]

/-- `Let $G$ be a group in which $x^2=1$ for every element $x$.`: `Let $G$ be a group.`, and the clause with
`element` as an element of `G`. -/
def inWhich (o : Items) : Option (List Items) := do
  let (a, w, r) ← cut [ph!", in which", ph!"in which"] o
  let remark : Bool := w.head? == some [44] && (match cut [ph!"be"] a with | some (_, _, np) => determinedBy np | none => false)
  let subj ← match a with | .mt ts :: .wd b _ :: _ => if b == w!"be" && (singles ts).any (·.length == 1) then some (Item.mt ts) else none | _ => none
  let p := posOf r
  let rec go : Items → Items × Nat
    | [] => ([], 0)
    | .wd w t :: .mt x :: r =>
      if [w!"element", w!"elements"].contains w && !isStatement x && !r.head?.any (·.isIn [w!"of", w!"in"]) then
        let (r', n) := go r
        (.wd w t :: .mt x :: say p ph!"of" ++ subj :: r', n + 1)
      else let (r', n) := go (.mt x :: r); (.wd w t :: r', n)
    | .wd w t :: r =>
      let (r', n) := go r
      if [w!"element", w!"elements"].contains w && !r.head?.any (·.isIn [w!"of", w!"in"]) then (.wd w t :: say p ph!"of" ++ subj :: r', n + 1)
      else (.wd w t :: r', n)
    | i :: r => let (r', n) := go r; (i :: r', n)
  let (r', n) := go r
  -- (the clause speaks of the object: by the element, or by its letter)
  if (n == 0 && !(lettersIn r).any (lettersIn [subj]).contains) || !startsClause r' then none
  some [say p ph!"let" ++ a, say p (if remark then [w!"hence", [44]] else ph!"suppose that") ++ r']

/-- `Let $H$ be a subgroup of a finite group $G$.`: the inner object first. -/
def innerObject (c : Ctx) (o : Items) : Option (List Items) := do
  let (a, w, r) ← cut [ph!"of a", ph!"of an", ph!"on a", ph!"on an", ph!"in a", ph!"in an", ph!"over a", ph!"over an"] o
  let ns := r.takeWhile fun x => match x with | .wd w _ => !goesOn.contains w | .ot t => t.tok == .punct 45 | _ => false
  let art ← (o.drop (a.length + 1)).head?
  match r.drop ns.length with
  | .mt ts :: rest =>
    if ns.isEmpty || !has [w!"be"] a || (introduces c ts).isEmpty || rest.any (·.isIn [w!"be"]) then none
    let p := posOf o
    some [say p ph!"let" ++ [.mt ts] ++ say p ph!"be" ++ [art] ++ ns, say p ph!"let" ++ a ++ say p (w.take 1) ++ [.mt ts] ++ rest]
  | _ => none

/-- `Let $f\colon A\to B$ be continuous on $A$ and …`: `Let $f\colon A\to B$ be a function.`, and what is said of `f`. -/
def mapObject (o : Items) : Step := match o with
  | .mt ts :: .wd b tb :: .wd a ta :: r =>
    match mapName ts with
    | some f =>
      if b != w!"be" || [w!"a", w!"an", w!"the", w!"two", w!"three", w!"some", w!"any", w!"as", w!"given", w!"defined", w!"such", w!"functions", w!"maps",
          w!"mappings", w!"its", w!"one"].contains a then [] else
      let p := posOf o
      let says := say p ph!"suppose that" ++ [fm p f] ++ say p ph!"is" ++ .wd a ta :: r
      [w!"function", w!"map"].map fun n => [say p ph!"let" ++ [.mt ts, .wd b tb] ++ say p [w!"a", n], says]
    | none => []
  | _ => []

/-- `Let $f\colon A\to B$ be a sub-additive function.`, where the article defines this noun: `Let $f\colon A\to B$ be a
function.`, and `$f$ is a sub-additive function`. -/
def mapNoun (o : Items) : Step := match o with
  | .mt ts :: .wd b tb :: .wd a ta :: r =>
    match mapName ts with
    | some f =>
      let head := r.takeWhile fun i => match i with | .wd w _ => ![w!"function", w!"map", w!"mapping"].contains w && !goesOn.contains w | .ot t => t.tok == .punct 45 | _ => false
      let isMap := (r[head.length]?).any (·.isIn [w!"function", w!"map", w!"mapping"])
      -- (`Let $f\colon A\to B$ be a contraction of $W$ to $s$.`: a noun with its phrases)
      let phrase := !isMap && head.length < r.length && (r[head.length]?).any (·.isIn [w!"of", w!"from", w!"to", w!"on", w!"in", w!"for", w!"with", w!"over", w!"at"])
      if b != w!"be" || !(a == w!"a" || a == w!"an") || head.isEmpty || !(phrase || (isMap && r.length == head.length + 1)) then [] else
      let p := posOf o
      [[say p ph!"let" ++ [.mt ts, .wd b tb] ++ say p ph!"a function", say p ph!"suppose that" ++ [fm p f] ++ say p ph!"is" ++ .wd a ta :: r]]
    | none => []
  | _ => []

def endless (ts : List PTok) : Bool := ts.any (·.tok == .cmd w!"infty")

/-- The words before the noun `interval`, `the open unit` and the like, say nothing more than the formula after it. -/
def fitsInterval (ws : Items) (ts : List PTok) : Bool := match intervalOf ts with
  | none => false
  | some (o, x, y, c) =>
    let mixed := (o == 40) != (c == 41)
    let is (n : Nat) (e : List PTok) : Bool := match e with | [t] => t.tok == .mnum n | _ => false
    let rec go : Items → Bool
      | [] => true
      | .wd h _ :: .ot t :: .wd w _ :: r => [w!"half", w!"semi"].contains h && t.tok == .punct 45 && [w!"open", w!"closed"].contains w && mixed && go r
      | .wd w _ :: r => go r &&
          (if w == w!"open" then o == 40 && c == 41
           else if w == w!"closed" then o == 91 && c == 93
           else if w == w!"compact" then o == 91 && c == 93 && !endless x && !endless y
           else if w == w!"bounded" || w == w!"finite" then !endless x && !endless y
           else if w == w!"unit" then is 0 x && is 1 y
           else w == w!"real")
      | _ => false
    go ws

/-- `let $I_x$ be the open interval $(x,x+1)$` behind a phrase (`For $x\in\mathbb{R}$, …`): `let $I_x=(x,x+1)$`. -/
def valueBehind (is : Items) : Step := (do
  let k ← (List.range is.length).find? fun k => k > 0 && (is[k]?).any (·.key == w!"let") && (is[k + 1]?).any (·.isM) && (is[k + 2]?).any (·.key == w!"be") &&
    (is[k + 3]?).any (·.key == w!"the")
  let .mt x ← is[k + 1]? | none
  let r := is.drop (k + 4)
  let n ← r.findIdx? (·.isIn [w!"interval", w!"set", w!"number"])
  let .mt v :: rest := r.drop (n + 1) | none
  let fits := if r[n]?.any (·.isIn [w!"interval"]) then fitsInterval (r.take n) v else n == 0
  if n > 5 || !fits || hasTopRel (bodyOf x) || hasTopRel (bodyOf v) then none
  let p := posOf (is.drop (k + 1))
  some [is.take (k + 1) ++ fm p (bodyOf x ++ [⟨.msym 61, p, true⟩] ++ bodyOf v) :: rest] : Option (List Items)).toList

/-- The words behind the formula of a definition, `rescaled surface` of `Let $D=(0,1)$ be the rescaled surface.` (or `denote`), each time with the value. Of
`$r_a\coloneqq-a$ denotes the reflection of $a$` the words before `of`, and the letter `a`, if the symbol and the value are written with it. -/
def wordsBehind (toks : List PTok) : List (Items × List PTok × Option Codes) :=
  let is := items (sentenceBody toks)
  let writes (x : Codes) (ts : List PTok) : Bool := (letters ts).any fun k => k == x || Math.markBase k == x
  (List.range is.length).filterMap fun k => do
    let .mt ts ← is[k]? | none
    if !(is[k + 1]?).any (·.isIn [w!"be", w!"denote", w!"denotes"]) || !(is[k + 2]?).any (·.isIn [w!"the", w!"a", w!"an", w!"its", w!"their"]) then none
    let (l, _, v) ← splitTop (fun t => t == .msym 61 || t == .cmd w!"coloneqq") (bodyOf ts)
    let ws := (is.drop (k + 3)).takeWhile fun i => match i with | .wd w _ => ![w!"and", w!"let"].contains w | i => i.key == [45]
    if ws.isEmpty then none
    let own : Option Codes := match is.drop (k + 3 + ws.length) with
      | .mt x :: r =>
        let ends : Bool := match r with
          | [] => true
          | a :: r' => (a.isIn [[44], [59]] && !r'.head?.any (·.isM)) || (a.isIn [w!"and"] && r'.head?.any (·.isIn [w!"let"]))
        (single x).filter fun x => ws.length > 1 && (ws.getLast?).any (·.isIn [w!"of"]) && ends && writes x l && writes x v
      | _ => none
    some (if own.isSome then ws.dropLast else ws, formulaOf 0 v, own)

/-- Words as a finding quotes them, `half-open interval`. -/
def wordsText (ws : Items) : Codes :=
  (ws.map (·.key)).foldl (fun acc w => if acc.isEmpty || w == [45] || acc.getLast? == some 45 then acc ++ w else acc ++ [32] ++ w) []

/-- The finding about a definition whose words say another interval than its formula: `Let $I$ denote the open interval $[0,1]$.`, `Let $I=(0,1)$ be the closed
interval.` -/
def wrongInterval (toks : List PTok) : Option Codes :=
  let is := items (sentenceBody toks)
  let kinds : List Codes := [w!"open", w!"closed", w!"compact", w!"half", w!"semi", w!"unit"]
  let behind : Option Codes := (wordsBehind toks).findSome? fun (ws, v, _) =>
    let kind := (ws.dropLast.reverse.takeWhile fun i => i.isIn kinds || i.key == [45]).reverse
    if !(ws.getLast?).any (·.isIn [w!"interval"]) || kind.isEmpty || (intervalOf v).isNone || fitsInterval kind v then none else
      some (w!"the words \"" ++ wordsText kind ++ w!" interval\" and the formula before them do not say the same")
  behind.orElse fun _ => (List.range is.length).findSome? fun k => do
    if !(is[k]?).any (·.isIn [w!"interval"]) then none
    let .mt ts ← is[k + 1]? | none
    let v := match splitTop (fun t => t == .msym 61 || t == .cmd w!"coloneqq") (bodyOf ts) with
      | some (_, _, r) => formulaOf 0 r
      | none => ts
    let ws := ((is.take k).reverse.takeWhile fun i => i.isIn kinds || i.key == [45]).reverse
    if ws.isEmpty || (intervalOf v).isNone || fitsInterval ws v then none
    some (w!"the words \"" ++ wordsText ws ++ w!" interval\" and the formula after them do not say the same")

/-- Nouns for sets of numbers: a pair that has such a name is an interval. -/
def setNouns : List Codes :=
  [w!"interval", w!"set", w!"subset", w!"subinterval", w!"segment", w!"range", w!"domain", w!"neighborhood", w!"neighbourhood", w!"ball", w!"support", w!"region"]

/-- `the [open|closed|half-open|…] interval $…$` at the front, where the words agree with the formula: the formula with what follows. -/
def intervalInWords (is : Items) : Option (Item × Items) := do
  let r ← after [ph!"the"] is
  let k ← r.findIdx? (·.isIn [w!"interval"])
  if k > 5 then none
  match r.drop (k + 1) with
  | .mt ts :: r' => if fitsInterval (r.take k) ts then some (.mt ts, r') else none
  | _ => none

/-- `Let $S$ be the set $\{1,2,3\}$.` (`the interval`, `the open interval`, `the number`): `Let $S=\{1,2,3\}$.`: the noun says what kind of value the
formula is. Also of two, `Let $A$ and $B$ be the sets $…$ and $…$.`, and of an equation, `Let $I=(0,1)$ be an open interval.` -/
def valueObject (c : Ctx) (o : Items) : Step := (do
  let p := posOf o
  let eq (x v : List PTok) : Option Item := do
    let s ← single x
    if c.avoid.contains s || hasTopRel (bodyOf v) || (splitTop (· == .msym 44) (bodyOf v)).isSome then none
    some (fm p (bodyOf x ++ [⟨.msym 61, p, true⟩] ++ bodyOf v))
  if let .mt x :: .wd b _ :: r := o then
    if let some (.mt v, []) := intervalInWords r then
      return ← if b != w!"be" then none else some [say p ph!"let" ++ [← eq x v]]
    if let some n := r.getLast? then
      if b == w!"be" && n.isIn [w!"interval"] && r.head?.any (·.isIn [w!"a", w!"an", w!"the"]) then
        let (l, e, v) ← splitTop isRelTok (bodyOf x)
        return ← if e.tok != .msym 61 || (single (formulaOf p l)).isNone || !fitsInterval (r.drop 1).dropLast (formulaOf p v) then none
          else some [say p ph!"let" ++ [.mt x]]
  match o with
  | [.mt x, .wd b _, .wd t _, .wd n _, .mt v] =>
    if b != w!"be" || t != w!"the" || ![w!"set", w!"number"].contains n then none
    some [say p ph!"let" ++ [← eq x v]]
  | [.mt x, .wd o1 _, .mt y, .wd b _, .wd t _, .wd n _, .mt v, .wd o2 _, .mt w] =>
    if o1 != w!"and" || o2 != w!"and" || b != w!"be" || t != w!"the" || ![w!"sets", w!"intervals", w!"numbers"].contains n then none
    some [say p ph!"let" ++ [← eq x v], say p ph!"let" ++ [← eq y w]]
  | _ => none : Option (List Items)).toList

/-- `Let …` in other sentences. -/
def letStep (c : Ctx) (r : Items) : Step :=
  let objs := objects (r.length + 1) [] r
  -- (`Let $m>1$ and $m\in A$.`: as `Let $m\in A$ and $m>1$.`)
  let split : Step := if objs.length ≤ 1 then [] else ((placesFirst c objs).map fun os => os.flatMap (objectSentences c)).toList
  let one (o : Option (List Items)) : Step := match o with | some s => [s] | none => []
  if objs.length > 1 then split else
  let changed := objectSentences c r
  (if changed == [say (posOf r) ph!"let" ++ r] then [] else [changed]) ++
  one ((chainObject c r).map ([·])) ++ one (boundedObjects c r) ++ one ((listObject c r).map ([·])) ++ one (objectCondition r) ++ one (inWhich r) ++ one (innerObject c r) ++ mapObject r ++
    mapNoun r ++ valueObject c r

/-- Whether `clausesOf` cuts the conditions `r` at an `and` without a comma that may stand inside one of them: `A if B and C`, `A or B and C`. -/
def cutsInside (r : Items) (cs : List Items) : Bool :=
  let joints : List Codes := [w!"or", w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided"]
  let rec go : Items → List Items → Bool
    | r, c :: d :: rest =>
      let r := r.drop c.length
      !(r.head?.any (·.key == [44]) || starts ph!"and that" r) || go (r.dropWhile (·.isIn [[44], w!"and", w!"that"])) (d :: rest)
    | _, _ => false
  (List.range r.length).any (fun i => (r[i]?).any (·.isIn joints) && startsClause (r.take i) && startsClause (r.drop (i + 1))) && go r cs

/-- `Suppose that A, that B, and that C`: a sentence for each condition. A condition that introduces its
object is `Let …`. -/
def supposeStep (c : Ctx) (is : Items) : Step :=
  let r? := after [ph!"suppose that", ph!"suppose further that", ph!"suppose also that", ph!"suppose moreover that", ph!"suppose furthermore that",
    ph!"suppose in addition that", ph!"suppose now that", ph!"assume that", ph!"assume further that", ph!"assume also that", ph!"assume moreover that",
    ph!"assume furthermore that", ph!"assume in addition that", ph!"assume now that", ph!"we assume that", ph!"we suppose that", ph!"we further assume that",
    ph!"we also assume that", ph!"let us assume that", ph!"let us suppose that", ph!"suppose", ph!"assume"] is
  match r? with
  | none => []
  | some r =>
    -- (`Suppose that $f$ is positive for $x>0$ and $x<1$.`: one assumption)
    let r := (rangeWithConditions c.avoid false r).getD r
    -- (`Suppose that $x>1$, so $x>0$.`: a consequence is no assumption)
    if (cut drawnLinks r).isSome || cutsInside r (clausesOf r) || rangeGoesOn c.avoid r then [] else
    -- (`Suppose that $m>1$ and $m\in A$.`: as `Suppose that $m\in A$ and $m>1$.`)
    match placesFirst c (clausesOf r) with
    | none => []
    | some parts =>
    let p := posOf is
    -- (the words of the sentence before its first condition: `Suppose now that` replaces the assumptions before it)
    let own := is.take (is.length - r.length)
    let lead := if has [w!"that"] own then own else say p ph!"suppose that"
    let step (s : Ctx × List Items) (cl : Items) : Ctx × List Items :=
      let (c, out) := s
      if let some l := kindsAlone c cl then
        ({ c with avoid := c.avoid ++ lettersIn cl }, out ++ l ++ [(if out.isEmpty then lead else say p ph!"suppose that") ++ cl]) else
      match introduction c cl with
      | some l => ({ c with avoid := c.avoid ++ lettersIn cl }, out ++ l)
      | none => match (if cl.any (·.isM) then objectClause c is cl else none) with
        | some (l, r) => ({ c with avoid := c.avoid ++ lettersIn l }, out ++ [l, say p ph!"suppose that" ++ r])
        -- (its letters are known in the conditions after it: `Assume that $x\in(0,1)$ is irrational.` is no `Let $x$ be an irrational number.`,
        -- which would introduce `x` again and drop the interval)
        | none => ({ c with avoid := c.avoid ++ lettersIn cl }, out ++ [(if out.isEmpty then lead else say p ph!"suppose that") ++ cl])
    let out := (parts.foldl step (c, [])).2
    let lost : Bool := has [w!"now"] own && !out.any (starts (lead.map (·.key)))
    (if lost || out == [is] || (out.length == 1 && (out.head?.map (·.map (·.key))) == some (is.map (·.key))) then [] else [out]) ++
    -- (`Suppose that A for every NP`: the binder in front)
    match clausesOf r with
    | [cl] => ((binderFirst c (some c.avoid) cl).map fun x => [lead ++ x]).toList
    | _ => []

/-- `Let $x$ be a real number and suppose that $x>1$.`, `Suppose that $n$ is odd, and write $m=n+1$.`: a sentence
for each verb. -/
def verbStep (is : Items) : Step :=
  let verbs : List (List Codes) := [ph!"suppose", ph!"assume", ph!"let", ph!"fix", ph!"write", ph!"set", ph!"put", ph!"define", ph!"denote"]
  if !(is.head?.any (·.isIn [w!"let", w!"suppose", w!"assume", w!"fix", w!"write", w!"set", w!"put", w!"define"])) then [] else
  let ends (i : Nat) : Bool := match after [ph!", and", ph!"; and", ph!"and", ph!",", ph!";"] (is.drop i) with
    | some r => match verbs.find? (starts · r) with
      | some v =>
        -- (`a finite set and set $n=…$`: the verb stands before a formula)
        if [ph!"suppose", ph!"assume"].contains v then true
        else if v == ph!"let" || v == ph!"fix" then (r.drop 1).any (·.isM)
        else match r.drop 1 with
          | .mt ts :: _ => v == ph!"denote" || isStatement ts || hasDef ts || (mapName ts).isSome
          | .wd b _ :: .mt _ :: _ => v == ph!"denote" && b == w!"by"
          | _ => false
      | none => false
    | none => false
  match (List.range is.length).find? fun i => i ≥ 2 && ends i with
  | some i => match after [ph!", and", ph!"; and", ph!"and", ph!",", ph!";"] (is.drop i) with
    | some r => [[is.take i, r]]
    | none => []
  | none => []

/-! ### Definitions -/

/-- The one formula of a noun phrase that names an object: `a real number $x$`. -/
def named (is : Items) : Option Item := match is.filterMap fun i => match i with | .mt ts => some ts | _ => none with
  | [ts] => if isStatement ts && (relsOf ts).length > 1 then none else match mapName ts with
    | some f => some (fm (posOf is) f)
    | none => match splitTop isRelTok (bodyOf ts) with
      | some (l, _, _) => some (fm (posOf is) l)
      | none => some (.mt ts)
  | _ => none

/-- `A real number $x$ is called small if A, and large otherwise.`: a definition for each name. -/
def otherwiseStep (is : Items) : Step := (do
  let (a, _, r) ← cutLast [ph!", and", ph!"and"] is
  let (nm, _, rest) ← cut [ph!"otherwise"] r
  let (s, v, b) ← cut [ph!"is called", ph!"is said to be", ph!"is"] a
  let (nm1, _, _) ← cut [ph!"if"] b
  let words (x : Items) : Bool := !x.isEmpty && x.all fun i => match i with | .wd w _ => !goesOn.contains w && !verbWords.contains w | _ => false
  let x ← named s
  let p := posOf r
  if !rest.isEmpty || !words nm || !words nm1 then none
  some [dropCommaEnd a, s ++ say p v ++ nm ++ say p ph!"if" ++ [x] ++ say p ph!"is not" ++ nm1] : Option (List Items)).toList

/-- `By a NAME we mean a NP $x$ such that A.`, `We define a NAME to be a NP $x$ such that A.`, `A NAME is a NP $x$ such that A.`: `A NP $x$ is called a NAME if A.` Also of an
object, `A fixed point of $f$ is a real number $y$ with $f(y)=y$.` -/
def meanStep (is : Items) : Step := (do
  let (nm, r) ← match after [ph!"by a", ph!"by an"] is, after [ph!"we define a", ph!"we define an"] is with
    | some r, _ => do
      let (nm, _, _) ← cut [ph!"we mean a", ph!"we mean an", ph!"we understand a", ph!"we understand an"] r
      some (is.take 2 |>.drop 1 |> (· ++ nm), (is.drop (2 + nm.length + 2)))
    | none, some r => do
      let (nm, p, _) ← cut [ph!"to be a", ph!"to be an", ph!"as a", ph!"as an"] r
      some ((is.take 3).drop 2 ++ nm, is.drop (3 + nm.length + p.length - 1))
    | none, none => do
      let (nm, _, _) ← cut [ph!"is a", ph!"is an"] is
      let ns := nm.takeWhile (!·.isM)
      let objs := nm.drop ns.length
      -- (the objects are letters, each after its preposition)
      let rec letters : Nat → Items → Bool
        | 0, _ => false
        | _ + 1, [.mt x] => (single x).isSome
        | f + 1, .mt x :: .wd p _ :: r => (single x).isSome && [w!"in", w!"on", w!"from", w!"to", w!"for", w!"with", w!"over", w!"and"].contains p && letters f r
        | _, _ => false
      if !(nm.head?.any (·.isIn [w!"a", w!"an"])) || !(objs.isEmpty || (letters nm.length objs && ns.length ≥ 3 && ns.getLast?.any (·.isIn [w!"of", w!"for", w!"in", w!"on"]))) then none
      some (nm, is.drop (nm.length + 1))
  let (np, _, cond) ← cut [ph!"such that", ph!"satisfying", ph!"with", ph!"for which", ph!"so that", ph!"that satisfies", ph!"which satisfies"] r
  let _ ← named np
  let p := posOf r
  some [np ++ say p ph!"is called" ++ nm ++ say p ph!"if" ++ cond] : Option (List Items)).toList

/-- `We say that a sequence $(a_n)$ of real numbers is summable if A.`, `A sequence $(a_n)$ of real numbers is called
summable if A.`: the object first (`Let $(a_n)$ be a sequence of real numbers.`). Also of two objects
(`Two integers $a$ and $b$ are called friends if A.`, `We call two integers $a$ and $b$ friends if A.`). -/
def definedObject (c : Ctx) (is : Items) : Step := (do
  let r := (after [ph!"we say that", ph!"we call"] is).getD is
  let two := after [ph!"two"] r
  let r1 := two.getD r
  -- (`we call two integers $a$ and $b$ friends`: the name behind the objects)
  let called : Option (Items × List Codes × Items) := if two.isNone || (after [ph!"we call"] is).isNone then none else
    let front := (r1.takeWhile (!·.isM)).length
    let objs := (((r1.drop front).takeWhile fun x => x.isM || x.isIn [[44], w!"and"]).reverse.dropWhile (!·.isM)).length
    let b := r1.drop (front + objs)
    if b.head?.any fun x => match x with | .wd w _ => !goesOn.contains w && !verbWords.contains w | _ => false then some (r1.take (front + objs), ph!"are called", b) else none
  let (s, v, b) ← called.orElse fun _ => cut [ph!"is called", ph!"are called", ph!"is said to be", ph!"are said to be", ph!"is", ph!"are"] r1
  if !has [w!"if", w!"iff", w!"when", w!"whenever"] b then none
  let ns := s.takeWhile (!·.isM)
  let objs := (s.drop ns.length).takeWhile fun x => x.isM || x.isIn [[44], w!"and"]
  let objs := (objs.reverse.dropWhile (!·.isM)).reverse
  let more := s.drop (ns.length + objs.length)
  let ms := objs.filterMap fun x => match x with | .mt ts => some ts | _ => none
  if ms.isEmpty || ns.isEmpty || has goesOn (ns.drop 1) || ms.any (fun ts => (introduces c ts).isEmpty) then none
  if two.isSome != (ms.length == 2) || (two.isNone && !ns.head?.any (·.isIn [w!"a", w!"an"])) then none
  let p := posOf is
  let subj : Items := objs.map fun x => match x with | .mt ts => (match mapName ts with | some f => fm p f | none => x) | _ => x
  let verb := if (v.head?) == some w!"are" then ph!"are" else ph!"is"
  some [say p ph!"let" ++ objs ++ say p ph!"be" ++ ns ++ more, say p ph!"we say that" ++ subj ++ say p verb ++ b] : Option (List Items)).toList

/-- `… if $-x\in A$ whenever $x\in A$` with a letter that nothing introduces: `for every $x\in A$`. -/
def wheneverEvery (c : Ctx) (is : Items) : Step := (do
  let (a, _, r) ← cutLast [ph!"whenever"] is
  let [.mt ts] := r | none
  let ls := introduces c ts
  if ls.isEmpty || !has [w!"if", w!"iff"] a then none
  -- (the letters that the sentence has before are none of them)
  let i := a.findIdx (·.isIn [w!"if", w!"iff"])
  if (lettersIn (a.take i)).any ls.contains then none
  some [a ++ say (posOf r) ph!"for every" ++ r] : Option (List Items)).toList

/-- `an $n$-times differentiable function`: `an $n$ times differentiable function`. -/
def timesHyphen : List PTok → List PTok
  | a :: h :: b :: r =>
    if a.tok == .mclose && h.tok == .punct 45 && b.tok == .word w!"times" then a :: b :: timesHyphen r else a :: timesHyphen (h :: b :: r)
  | ts => ts

/-! The objects of a definition: `The \emph{weight} of a real number $x$ with $x>1$ is $w(x)=(x-1)^2$.` defines the weight of these numbers alone, `For a real number
$x$ with $x>1$, the weight of $x$ is $w(x)=(x-1)^2$.` An object goes to the front with all that is said of it (`objectInFront`). Behind the name nothing
reads these words, and the definition would lose them (`nameSays`, `Grammar.nameRestricts`). -/

/-- The words that lead to an object in a name, `the weight of $x$`, `the energy at time $t$`. -/
def objectLinks : List Codes := [w!"of", w!"at", w!"for", w!"in", w!"on", w!"between", w!"from", w!"to", w!"by", w!"over", w!"under", w!"with", w!"and"]

/-- The words that open the phrase of a new object, `a real number`, `any point`, `two integers`. -/
def objectOpeners : List Codes := [w!"a", w!"an", w!"any", w!"each", w!"every", w!"all", w!"both", w!"two", w!"three", w!"four"]

def opensObject (is : Items) : Bool := is.head?.any (·.isIn objectOpeners)

/-- Where the words in front of the piece `j` begin, back to the word that leads to them. -/
def wordsAt (s : Items) (j : Nat) : Nat := j - ((s.take j).reverse.takeWhile fun i => !i.isM && !i.isIn ([44] :: objectLinks)).length

/-- Nouns that say of a letter only that it is a number, `the effect of a parameter $r$`. -/
def plainNouns : List Codes := [w!"number", w!"parameter", w!"constant", w!"level", w!"time", w!"scalar", w!"value", w!"variable", w!"argument", w!"quantity", w!"angle"]

/-- The words for a kind of number, and adjectives of functions, sets and sequences: what a name says of a letter in front of it, `the weight of the integer $n$`. -/
def kindWords : List Codes := formSigns ++ formKinds.filter (![w!"number", w!"numbers", w!"real"].contains ·) ++
  [w!"continuous", w!"differentiable", w!"smooth", w!"bounded", w!"increasing", w!"decreasing", w!"nondecreasing", w!"nonincreasing", w!"monotone", w!"convex",
    w!"concave", w!"measurable", w!"integrable", w!"finite", w!"infinite", w!"countable", w!"nonempty", w!"compact", w!"convergent", w!"symmetric", w!"invertible"]

/-- The phrase of the formula `j` of a name: where it begins, and its words in front of a definition. `the weight of a real number $x$`: `a real number`; `the weight of
the integer $n$`: `an integer`; `the effect of a parameter $r$`: none. Words that say nothing of the letter are the name's, `the energy at time $t$`: the phrase is the formula. -/
def phraseAt (s : Items) (j : Nat) : Nat × Items :=
  let near (j : Nat) : Items := (s.take j).reverse.takeWhile fun i => !i.isM && !i.isIn ([44] :: objectLinks)
  let ws := near j
  let kinds := kindWords ++ [w!"number", w!"numbers", w!"real"] ++ formObjects
  match ws.findIdx? (·.isIn (w!"the" :: objectOpeners)) with
  | some n =>
    let said := ws.take n
    let plural := said.head?.any fun i => (Grammar.DefForm.singular i.key).isSome
    if (ws[n]?).any (·.isIn [w!"the"]) then
      (if has (kindWords ++ formObjects) said then (j - n - 1, (if plural then [] else say (posOf said) [w!"a"]) ++ said.reverse) else (j, []))
    else if n > 0 && said.all (·.isIn plainNouns) then (j - n - 1, []) else (j - n - 1, (s.drop (j - n - 1)).take (n + 1))
  | none => match (List.range ws.length).reverse.find? fun n => (ws[n]?).any (·.isIn kinds) with
    | none => (j, [])
    | some n =>
      let k := j - n - 1
      -- (`a set of real numbers $A$`)
      let before := near (k - 1)
      let k := match before.findIdx? (·.isIn objectOpeners) with
        | some m => if (s[k - 1]?).any (·.isIn [w!"of"]) then k - 1 - m - 1 else k
        | none => k
      let words := (s.take j).drop k
      (k, if words.all (·.isIn (w!"real" :: plainNouns)) then [] else words)

/-- Whether the words behind a letter say something of it: `with $x>1$`, `greater than $1$`, `in $[0,1]$`, `, where $x>1$,`. `apart`: in the name of a distance,
`the distance of $x$ from $[0,1]$`. -/
def saysMore (apart : Bool) (r : Items) : Bool :=
  let r := dropComma r
  let isRange (ts : List PTok) : Bool := match bodyOf ts with
    | t :: b => [.msym 91, .csym 123, .cmd w!"mathbb"].contains t.tok || (t.tok == .msym 40 && b.any (·.tok == .msym 44))
    | [] => false
  r.head?.any (·.isIn [w!"such", w!"satisfying", w!"that", w!"which", w!"whose", w!"where", w!"having", w!"greater", w!"less", w!"larger", w!"smaller",
    w!"strictly", w!"not", w!"other", w!"different", w!"between", w!"without", [40]]) || (starts ph!"with" r && !starts ph!"with respect" r) ||
    (after [ph!"at least", ph!"at most", ph!"of at", ph!"for which"] r).isSome || (match r with
      | .wd w _ :: .mt ts :: _ => (w == w!"in" && (single ts).isNone) || (w == w!"from" && !apart && isRange ts)
      | _ => false)

/-- Whether a name says more of the letters `own` than the letters themselves: `the weight of $x>1$`, `the weight of $x$ with $x>1$`. -/
def saidOf (apart : Bool) (own : List Codes) : Items → Bool
  | [] => false
  | .mt ts :: r => ((letters ts).any own.contains && (isStatement ts || (mapName ts).isSome || saysMore apart r)) || saidOf apart own r
  | _ :: r => saidOf apart own r

/-- Whether the name `s` is the name of a distance. -/
def namesDistance (s : Items) : Bool := has [w!"distance", w!"distances", w!"deviation", w!"difference"] s

/-- Whether a definition that drops the name `s` loses what it says of the letters `own`, or of an object without a letter (`the weight of a positive integer`).
`avoid`: the letters in force, for which `the function $f$` says nothing new. -/
def nameSays (avoid own : List Codes) (s : Items) : Bool :=
  !own.isEmpty && (saidOf (namesDistance s) own s || s.zipIdx.any fun (i, j) => match i with
    | .mt ts => (letters ts).any own.contains && (match phraseAt s j with
      | (_, []) => false
      | (k, ws) => !(s[k]?).any (·.isIn [w!"the"]) || has kindWords ws || !(letters ts).all avoid.contains)
    | _ => i.isIn [w!"a", w!"an", w!"any", w!"each", w!"every"] &&
      let r := s.drop (j + 1)
      let ws := r.takeWhile fun x => !x.isM && !x.isIn ([44] :: objectLinks ++ [w!"greater", w!"less", w!"larger", w!"smaller", w!"such", w!"that", w!"which", w!"not"])
      match r.drop ws.length with
      | .mt _ :: _ => false
      | e => has [w!"integer", w!"prime", w!"number"] ws &&
          (has (formSigns ++ formKinds.filter (![w!"number", w!"real"].contains ·)) ws || (saysMore true e && !e.head?.any (·.isIn [[44]]))))

/-- `The height of $x$ is $h(x)=e$.`: the words are the name of the quantity, as in `The energy is defined
by $E(x)=e$.` Its letters stand alone there: what else a name says of them (`the height of the integer $n$`, `the height of $x>1$`) the definition would lose. -/
def quantityStep (c : Ctx) (is : Items) : Step := (do
  let (s, _, r) ← cut [ph!"is defined as", ph!"is defined by", ph!"is given by", ph!"is"] is
  let [.mt ts] := r | none
  let (l, e, _) ← splitTop isRelTok (bodyOf ts)
  let h ← defHead l
  -- (`the effect of a parameter $r$ is $E(r)\coloneqq r^2$`: the noun says nothing of `r`)
  if !(e.tok == .msym 61 || (isDefSign e && has plainNouns s)) || h.args.isEmpty || !s.head?.any (·.key == w!"the") then none
  let ls := lettersIn s
  if ls.isEmpty || ls != (h.args.map fun a => symKey ⟨a, 0, true⟩) || has [w!"and", w!"or", w!"such", w!"with"] s || nameSays c.avoid ls s then none
  some [say (posOf is) ph!"define" ++ r] : Option (List Items)).toList

/-- `Let $H_n$ denote the $n$-th harmonic number, i.e., $H_n=e$.`, `For $n\ge1$ let $H_n=e$ be the $n$-th
harmonic number.`: the name in words says nothing beside the formula. -/
def ordinalName (is : Items) : Step :=
  let ordinal (r : Items) : Option Items := match r with
    | .wd t _ :: .mt _ :: r => if t != w!"the" then none else
        -- (`$n$-th`, `$n$th`)
        let r : Items := match r with | .ot p :: r' => if p.tok == Tok.punct 45 then r' else r | _ => r
        match r with
        | .wd th _ :: r => if [w!"th", w!"st", w!"nd", w!"rd"].contains th then
            let nm := r.takeWhile fun x => match x with | .wd w _ => !goesOn.contains w && !verbWords.contains w && w != w!"defined" | _ => false
            if nm.isEmpty then none else some (r.drop nm.length) else none
        | _ => none
    | _ => none
  match cut [ph!"denote", ph!"be"] is with
  | some (a, _, r) =>
    match ordinal r with
    | some [] => if a.getLast?.any (fun i => match i with | .mt ts => isStatement ts | _ => false) then [[a]] else []
    | some r => match after [ph!", i.e. ,", ph!", i.e.", ph!", that is ,", ph!", that is"] r with
      | some [.mt ts] => if isStatement ts && a.getLast?.any (·.isM) then [[a.dropLast ++ [.mt ts]]] else []
      | _ => match after [ph!", defined by", ph!"defined by", ph!", given by", ph!", defined recursively by"] r with
        | some r' => [[a ++ say (posOf r) ph!"be the sequence defined by" ++ r']]
        | none => []
    | none => []
  | none => []

/-- `… is called NAME if A for every NP`: `… if for every NP, A`. The letters of the binder are new, so the
subject has none of them. -/
def definitionBinder (c : Ctx) (is : Items) : Step := (do
  let (s, w, r) ← cut [ph!"if and only if", ph!"if", ph!"iff", ph!"whenever", ph!"provided that"] is
  if (clausesOf r).length != 1 then none
  let (_, _, q) ← cutLast [ph!"for all", ph!"for every", ph!"for each", ph!"for any", ph!"for"] r
  let ls := newLetters c q
  if ls.isEmpty || ls.any (lettersIn s).contains then none
  let r' ← binderFirst c none r
  some [s ++ say (posOf r) w ++ r'] : Option (List Items)).toList

/-- The words of a value and the formulas in them as one formula: `the length of $P$` is `@the length of $(P)`, a name that
`Elab.wordValue` looks up in the vocabulary. No formula of the words is a statement or a list. -/
def wordsOfValue (is : Items) : Option (List PTok) := do
  let r ← after [ph!"the"] is
  let p := posOf is
  if !(r.all fun i => match i with | .ot t => t.tok == .punct 45 | _ => true) || !r.head?.any (!·.isM) then none
  let args := r.filterMap fun i => match i with | .mt ts => some (bodyOf ts) | _ => none
  if args.isEmpty || args.any (fun a => a.isEmpty || hasTopRel a || (splitTop (· == .msym 44) a).isSome) then none
  let words := ((r.map fun i => if i.isM then w!"$" else i.key).intersperse [32]).flatten
  some ([⟨.cmd (w!"@the " ++ words), p, true⟩, ⟨.msym 40, p, true⟩] ++ (args.intersperse [⟨.msym 44, p, true⟩]).flatten ++ [⟨.msym 41, p, true⟩])

/-- The symbol that a sentence defines and the words of its value, `the …`: `let $f(x)$ be the …`, `let $f(x)$ denote the …`,
`we denote by $f(x)$ the …`, `we denote the … by $f(x)$`, `the … is denoted by $f(x)$`, `define $f(x)$ to be the …`
(`as the …`), `we write $f(x)$ for the …`. -/
def symbolAndWords (is : Items) : Option (List PTok × Items) := do
  let r := (after [ph!"we", ph!"let us"] is).getD is
  let first (vs : List (List Codes)) (links : List (List Codes)) : Option (List PTok × Items) := do
    let r ← after vs r
    match r with
    | .mt t :: r' => (after links r').map (t, ·)
    | _ => none
  let last (r : Items) (links : List (List Codes)) : Option (List PTok × Items) := do
    let (w, _, t) ← cutLast links r
    match t with
    | [.mt t] => some (t, w)
    | _ => none
  let (t, w) ← first [ph!"let"] [ph!"be", ph!"denote", ph!"be defined as", ph!"stand for"] <|>
    first [ph!"denote by", ph!"also denote by"] [[]] <|>
    first [ph!"define", ph!"set", ph!"put"] [ph!"to be", ph!"as", ph!"to be defined as"] <|>
    first [ph!"write"] [ph!"for"] <|>
    ((after [ph!"denote"] r).bind fun r => last r [ph!"by"]) <|>
    last is [ph!"is denoted by", ph!"will be denoted by"]
  if starts ph!"the" w && !(starts ph!"the set of" w || starts ph!"the class of" w || starts ph!"the family of" w || starts ph!"the collection of" w) then some (t, w) else none

/-- A definition by words that the vocabulary has a notion for: `For $v\in V$, we write $N(v)$ for the neighborhood of $v$ in
$G$.` is `For $v\in V$, define $N(v)\coloneqq VALUE$.` (`wordsOfValue`). An object that the words introduce, `for the length
of a walk $P$ in $G$`, is bound first: `Let $P$ be a walk in $G$.` -/
def valueInWords (c : Ctx) (is : Items) : Step := (do
  let (pre, b) := front 1 is
  let (t, w) ← symbolAndWords b
  let p := posOf b
  -- (a symbol with arguments or without: a definition; another formula, `$G/\pi$`: a notation)
  let define (w : Items) : Option Items := do
    let v ← match w with
      -- (`the set $\{…\}$`: the formula is the value)
      | [.wd _ _, .wd n _, .mt v] => if [w!"set", w!"interval", w!"number"].contains n then some (bodyOf v) else wordsOfValue w
      | _ => wordsOfValue w
    if (defHead (bodyOf t)).isSome then some (say p ph!"define" ++ [.mt (formulaOf p (bodyOf t ++ [⟨.cmd w!"coloneqq", p, true⟩] ++ v))])
    else if hasTopRel (bodyOf t) then none
    else some (say p ph!"we write" ++ [.mt t] ++ say p ph!"for" ++ [fm p v])
  match cut [ph!"a", ph!"an"] (w.drop 1) with
  | none => do some [pre ++ (← define w)]
  | some (h, a, np) =>
    -- (`a walk $P$ in $G$`: its letter is new, and nothing follows it but its complement)
    let i ← np.findIdx? (·.isM)
    let x ← match np[i]? with | some (.mt x) => some x | _ => none
    if (single x).isNone || !(newLetters c [.mt x] == letters x) || has goesOn (np.take i) || !pre.isEmpty then none
    -- (a notation is no definition of a symbol with arguments, and in the running text the object would stay after it)
    if !c.inResult && !c.inProof && (defHead (bodyOf t)).isNone then none
    let d ← define (w.take 1 ++ h ++ [.mt x])
    some [say p ph!"let" ++ [.mt x] ++ say p ph!"be" ++ say p a ++ np.take i ++ np.drop (i + 1), d] : Option (List Items)).toList

/-- `For a walk $P$ in $G$, D` (`for every`, `for any`, `given`) before a definition `D`: `Let $P$ be a walk in $G$.`, and
`D`. -/
def objectOfDefinition (c : Ctx) (is : Items) : Step := (do
  let r ← after [ph!"for", ph!"given", ph!"for each", ph!"for any", ph!"for every", ph!"for all"] is
  let r := (after [ph!"every", ph!"each", ph!"any", ph!"a", ph!"an"] r).getD r
  let i ← r.findIdx? fun x => x.key == [44] || x.isIn [w!"we", w!"let", w!"define", w!"denote", w!"put", w!"set", w!"write"]
  let np := r.take i
  let j ← np.findIdx? (·.isM)
  let x ← match np[j]? with | some (.mt x) => some x | _ => none
  let ns := np.take j
  -- (`For $x\in\mathbb{R}$, we call a real number $y$ close if …`)
  if ns.isEmpty && np.length == 1 && isStatement x && !(introduces c x).isEmpty && has [w!"call", w!"called", w!"say", w!"said"] (r.drop i) then
    return [say (posOf is) ph!"let" ++ [.mt x], dropComma (r.drop i)]
  if ns.isEmpty || has goesOn ns || (single x).isNone || (introduces c x).isEmpty then none
  let plural := (ns.getLast?.map (·.key)).any fun h => (Grammar.DefForm.singular h).isSome
  if plural then none
  let p := posOf is
  let an := ns.head?.any fun y => match y.key with | k :: _ => [97, 101, 105, 111].contains k | [] => false
  some [say p ph!"let" ++ [.mt x] ++ say p [w!"be", if an then w!"an" else w!"a"] ++ ns ++ np.drop (j + 1), dropComma (r.drop i)] : Option (List Items)).toList

/-- `We call $x\in X$ NAME if A.`, `We say that $A\subseteq X$ is NAME if A.`, `$f\colon X\to Y$ is called NAME if A.`: the subject with
the noun that its formula says (`an element $x\in X$`, `a set $A\subseteq X$`, `a function $f\colon X\to Y$`). -/
def formulaSubject (is : Items) : Step :=
  let nouns (ts : List PTok) : List (List Codes) := match mapName ts with
    | some f => if (single (formulaOf 0 f)).isSome then [ph!"a function", ph!"a map"] else []
    | none => match splitTop isRelTok (bodyOf ts) with
      | some (l, rel, d) =>
        if (single (formulaOf 0 l)).isNone || hasTopRel d then [] else
        let set : List Tok := (inner d).map (·.tok)
        let bb (k : Nat) : Bool := set == [.cmd w!"mathbb", .lbrace, .mvar k, .rbrace]
        if rel.tok == .cmd w!"in" then
          (if bb 82 then [ph!"a real number"] else if bb 90 then [ph!"an integer"] else [ph!"an element"])
        else if [Tok.cmd w!"subseteq", .cmd w!"subset"].contains rel.tok then [ph!"a set"] else []
      | none => []
  let put (a r : Items) : Step := match r with
    | .mt ts :: r' => (nouns ts).map fun n => [a ++ say (posOf r) n ++ .mt ts :: r']
    | _ => []
  match after [ph!"we call", ph!"we say that", ph!"we also call", ph!"we also say that"] is with
  | some r => put (is.take (is.length - r.length)) r
  | none => match is with
    | .mt _ :: .wd v _ :: .wd n _ :: _ => if v == w!"is" && (n == w!"called" || n == w!"said") then put [] is else []
    | _ => []

/-- `A set $A\subseteq\mathbb{R}$ is called tame if it is bounded.`, `We say that $x$ is calm if it is positive.`: `it` is the subject, the
one object before it. -/
def itOfSubject (is : Items) : Step :=
  let j := is.findIdx (·.isM)
  match is[j]? with
  | some (.mt ts) =>
    let letter : Option (List PTok) := match mapName ts with
      | some f => some f
      | none => some (match splitTop isRelTok (bodyOf ts) with | some (l, _, _) => l | none => bodyOf ts)
    match letter with
    | some l => if (single (formulaOf 0 l)).isNone || j == 0 || !(is[j - 1]?).any (fun x => !x.isM && (x.key == w!"that" || !x.isIn goesOn)) then [] else
      (pronounStep (is.set j (fm (posOf (is.drop j)) l))).map fun v => v.map fun s => s.set j (.mt ts)
    | none => []
  | _ => []

/-- `We call a set $A$ of real numbers NAME if A.`, `We call a sequence $(x_n)$ of integers NAME if A.`: `A set $A$ of real numbers is called NAME
if A.` The complement of the noun ends with its plural, and the name follows it. -/
def calledStep (is : Items) : Step := (do
  let r ← after [ph!"we call", ph!"we also call", ph!"we shall call", ph!"we will call"] is
  let j ← r.findIdx? (·.isM)
  if j == 0 || (r.take j).any (fun x => x.isIn [w!"if", w!"when", w!"of", w!"is"]) || !(r[j + 1]?).any (·.isIn [w!"of"]) then none
  let rest := r.drop (j + 2)
  let ws := rest.takeWhile fun x => match x with | .wd w _ => ![w!"if", w!"when", w!"whenever", w!"provided", w!"and", w!"or", w!"in", w!"is"].contains w | .ot t => t.tok == .punct 45 | _ => false
  if !(rest[ws.length]?).any (·.isIn [w!"if", w!"when", w!"whenever", w!"provided"]) then none
  let k ← (List.range (ws.length - 1)).reverse.find? fun i => (ws[i]?).any fun x => match x with | .wd w _ => (Grammar.DefForm.singular w).isSome | _ => false
  some [r.take (j + 2) ++ ws.take (k + 1) ++ say (posOf is) ph!"is called" ++ ws.drop (k + 1) ++ rest.drop ws.length] : Option (List Items)).toList

/-- The steps of a definition. -/
def definitionSteps (c : Ctx) (is : Items) : Step :=
  formulaSubject is ++ calledStep is ++ itOfSubject is ++
  valueInWords c is ++ objectOfDefinition c is ++
  otherwiseStep is ++ quantityStep c is ++ ordinalName is ++ wheneverEvery c is ++ definedObject c is ++ meanStep is ++ definitionBinder c is

/-! ### Fixed phrases, in every sentence -/

/-- `for every two distinct points $x,y\in X$`, `for any pair of distinct $x,y\in X$`: `for all distinct $x,y\in X$`. -/
def distinctStep (is : Items) : Step := (do
  let (a, _, r) ← cut [ph!"for every two distinct", ph!"for any two distinct", ph!"for each two distinct", ph!"for every pair of distinct",
    ph!"for any pair of distinct", ph!"for each pair of distinct", ph!"for all pairs of distinct", ph!"for every two different",
    ph!"for any two different", ph!"for all different"] is
  let q ← r.find? (·.isM)
  let i := r.findIdx (·.isM)
  let more := (r.drop (i + 1)).takeWhile fun x => x.isM || x.isIn [w!"and"]
  -- (two letters: `$x,y$`, `$x,y\in X$`, `$x$ and $y$`)
  let ts ← match q with | .mt ts => some ts | _ => none
  let l := match splitTop isRelTok (bodyOf ts) with | some (l, _, _) => l | none => bodyOf ts
  let n := match singles (formulaOf 0 l) with | some ls => ls.length | none => 0
  if !(n == 2 || (n == 1 && more.length == 2)) then none
  some [a ++ say (posOf r) ph!"for all distinct" ++ r] : Option (List Items)).toList

/-- `for all distinct $x,y\in X$`, `for any two distinct elements $x$ and $y$ of $X$`, `whenever $x,y\in X$ are distinct`: `for all
$x,y\in X$ with $x\neq y$`. Three distinct objects are different in pairs. -/
def distinctCondition (is : Items) : Step := (do
  let two := [ph!"for every two distinct", ph!"for any two distinct", ph!"for each two distinct", ph!"for all pairs of distinct",
    ph!"for every pair of distinct", ph!"for any pair of distinct", ph!"for each pair of distinct", ph!"for every two different", ph!"for any two different"]
  let differ (p : Nat) (ls : List Codes) : Option Item := do
    let toks ← ls.mapM Grammar.nameTok
    let t (k : Tok) : PTok := ⟨k, p, true⟩
    let ne (a b : Tok) : List PTok := [t a, t (.cmd w!"neq"), t b]
    match toks with
    | [a, b] => some (fm p (ne a b))
    | [a, b, d] => some (fm p (ne a b ++ [t (.cmd w!"land")] ++ ne b d ++ [t (.cmd w!"land")] ++ ne a d))
    | _ => none
  let namesOf (ts : List PTok) : Option (List Codes) := singles (formulaOf 0 (match splitTop isRelTok (bodyOf ts) with | some (l, _, _) => l | none => bodyOf ts))
  match cutLast [ph!"whenever"] is with
  | some (a, _, [.mt ts, .wd v _, .wd d _]) =>
    if v != w!"are" || ![w!"distinct", w!"different"].contains d || !hasTopRel (bodyOf ts) then none
    some [a ++ say (posOf is) ph!"for all" ++ [.mt ts] ++ say (posOf is) ph!"with" ++ [← differ (posOf is) (← namesOf ts)]]
  | _ =>
  let (a, w, r) ← cut (two ++ [ph!"for all distinct", ph!"for any distinct", ph!"for all different"]) is
  let ns := r.takeWhile fun x => !x.isM
  if ns.any (fun x => match x with | .wd w _ => goesOn.contains w | _ => true) then none
  -- (the letters: `$x,y$`, `$x,y\in X$`, `$x$ and $y$`)
  let (objs, ls, rest) ← match r.drop ns.length with
    | .mt x :: .wd o t :: .mt y :: rest =>
      if o == w!"and" && (single x).isSome then do some ([Item.mt x, .wd o t, .mt y], (← namesOf x) ++ (← namesOf y), rest)
      else do some ([Item.mt x], ← namesOf x, .wd o t :: .mt y :: rest)
    | .mt x :: rest => do some ([Item.mt x], ← namesOf x, rest)
    | _ => none
  if two.contains w && ls.length != 2 then none
  -- (their complement, `of $X$`, and then the end of the phrase)
  let comp := match rest with | .wd o t :: .mt g :: _ => if [w!"of", w!"in", w!"on"].contains o then [Item.wd o t, .mt g] else [] | _ => []
  let tail := rest.drop comp.length
  let p := posOf r
  -- (a clause that follows without a comma, `for every two distinct vertices $u,w\in X$ the distance …`)
  let tail ← if tail.isEmpty || tail.head?.any (·.key == [44]) then some tail
    else if startsClause tail && !(match tail with | .mt _ :: _ => true | _ => false) then some (say p ph!"," ++ tail) else none
  some [a ++ say p ph!"for all" ++ ns ++ objs ++ comp ++ say p ph!"with" ++ [← differ p ls] ++ tail] : Option (List Items)).toList

def quantifiedFor : List (List Codes × List Codes) := [(ph!"for all", ph!"for all"), (ph!"for every", ph!"for every"), (ph!"for each", ph!"for each"),
  (ph!"for any", ph!"for any"), (ph!"for some", ph!"for some"), (ph!"for at least one", ph!"for some"), (ph!"for", ph!"for all")]

/-- `A if and only if, for every $u\in X$, B`, `Suppose that, for every …, B`, `If, for every …, A, then B`: a quantifier phrase
between commas after a connective. The first comma says nothing. (`given $\varepsilon>0$` there is `for every $\varepsilon>0$`.) So also
`Suppose that, if A, then B`. -/
def setOffStep (is : Items) : Step := (do
  let after' (k : Nat) : Option Items := do
    let l ← is[k - 1]?
    if k == 0 || !l.isIn [w!"if", w!"iff", w!"that", w!"when", w!"whenever", w!"provided"] || !(is[k]?).any (·.key == [44]) then none
    let r := is.drop (k + 1)
    let r ← if (quantifiedFor.any fun e => starts e.1 r) || (l.isIn [w!"that"] && r.head?.any (·.isIn [w!"if", w!"whenever", w!"when"])) then some r else
      match r with
      | .wd g t :: .mt x :: r' => if g == w!"given" && hasTopRel (bodyOf x) then some (say t.pos ph!"for every" ++ Item.mt x :: r') else none
      | _ => none
    -- (the phrase ends with a comma, or with `then`, and has a formula)
    let q := r.takeWhile fun i => i.key != [44]
    if (q.length == r.length && !(r.head?.any (·.isIn [w!"if"]) && has [w!"then"] r)) || !q.any (·.isM) then none
    some r
  let k ← (List.range is.length).find? fun k => (after' k).isSome
  some [is.take k ++ (← after' k)] : Option (List Items)).toList

/-- The set of numbers that a plural noun names, and what an adjective before it adds: `integers`, `real numbers`,
`positive integers`. (Not `natural numbers`: the article says whether `0` is one.) -/
def numberKind (ws : List Codes) : Option (Codes × List Tok) :=
  let kinds : List (List Codes × Codes × List Tok) := [
    (ph!"integers", w!"Z", []), (ph!"positive integers", w!"Z", [.cmd w!"ge", .mnum 1]), (ph!"nonnegative integers", w!"Z", [.cmd w!"ge", .mnum 0]),
    (ph!"real numbers", w!"R", []), (ph!"positive real numbers", w!"R", [.msym 62, .mnum 0]),
    (ph!"nonnegative real numbers", w!"R", [.cmd w!"ge", .mnum 0]), (ph!"rational numbers", w!"Q", []), (ph!"complex numbers", w!"C", [])]
  (kinds.find? (·.1 == ws)).map (·.2)

/-- `the set of all integers $n$ with $n^2<10$`, `the set of all $x\in A$ such that $f(x)=0$ for some $f\in F$`: the set
`$\{n\in\mathbb{Z} : n^2<10\}$`. The condition is one formula, with the quantifier that follows it. -/
def setInWords (c : Ctx) (is : Items) : Step := (do
  let (a, _, r) ← cut [ph!"the set of all", ph!"the set of those", ph!"the set of"] is
  let ns := r.takeWhile fun x => !x.isM
  let .mt x :: r1 := r.drop ns.length | none
  let p := posOf r
  let t (k : Tok) : PTok := ⟨k, p, true⟩
  let (elem, extra, name) : List PTok × List PTok × Codes ← if ns.isEmpty then do
      let (l, rel, d) ← splitTop isRelTok (bodyOf x)
      if rel.tok != .cmd w!"in" || hasTopRel d then none
      some (bodyOf x, [], ← single l)
    else do
      let n ← single x
      let (dom, cond) ← numberKind (ns.map (·.key))
      some (bodyOf x ++ [t (.cmd w!"in"), t (.cmd w!"mathbb"), t .lbrace] ++ (dom.map fun ch => t (.mvar ch)) ++ [t .rbrace],
        (if cond.isEmpty then [] else bodyOf x ++ cond.map t ++ [t (.msym 44)]), n)
  if c.avoid.contains name then none
  let r2 ← after [ph!"such that", ph!"with", ph!"satisfying", ph!"for which", ph!"that satisfy"] r1
  let .mt φ :: r3 := r2 | none
  if !isStatement φ || !(letters φ).contains name then none
  -- (`… for some $f\in F$`, `… for all $y\in B$`)
  let quant (q : List Codes) (r : Items) : Option (List PTok × Items) := do
    let .mt y :: r' ← after [q] r | none
    let (l, rel, _) ← splitTop isRelTok (bodyOf y)
    if rel.tok != .cmd w!"in" || (singles (formulaOf 0 l)).isNone then none
    some (bodyOf y ++ [t (.msym 44)], r')
  let (front, r4) : List PTok × Items := match [ph!"for some", ph!"for at least one"].findSome? fun e => quant e r3 with
    | some (q, r) => (t (.cmd w!"exists") :: q, r)
    | none => match [ph!"for all", ph!"for every", ph!"for each", ph!"for any"].findSome? fun e => quant e r3 with
      | some (q, r) => (t (.cmd w!"forall") :: q, r)
      | none => ([], r3)
  -- (nothing else may belong to the condition)
  if !(r4.isEmpty || r4.head?.any fun i => i.isIn verbWords || i.key == [44] || i.isIn [w!"by"]) then none
  let set := [t (.csym 123)] ++ elem ++ [t (.msym 58)] ++ extra ++ front ++ bodyOf φ ++ [t (.csym 125)]
  some [a ++ say p ph!"the set" ++ [fm p set] ++ r4] : Option (List Items)).toList

/-- Whether a formula is a name (`$S$`, `$S_n$`, `$I(a)$`): outside its brackets and its indices it is one letter, which does not show how its
value is made. -/
def isValueName (ts : List PTok) : Bool :=
  let letter (t : Tok) : Bool := match t with
    | .mvar _ => true
    | .cmd n => isLetterCmd n || Math.wFonts.contains n || n == w!"text"
    | _ => false
  let rec marks : List Tok → Bool
    | [] => true
    | .msym 39 :: r => marks r
    | [s] => s == .msym 95 || s == .msym 94
    | s :: _ :: r => (s == .msym 95 || s == .msym 94) && marks r
  match ((withTop 0 (bodyOf ts)).filter (·.2)).map (·.1.tok) with
  | t :: r => letter t && marks r
  | [] => false

/-- Whether a formula may stand behind a noun for the value of an operation: `the sum $a+b$`, `the sum $S_n$`, not `the sum $ab$`. A noun that
names no operation says nothing of the formula. -/
def fitsNoun (n : Codes) (ts : List PTok) : Bool :=
  let ops : List Codes := [w!"sum", w!"product", w!"quotient", w!"ratio", w!"difference", w!"integral", w!"limit", w!"union", w!"intersection"]
  let more : List Codes := [w!"oplus", w!"bigoplus", w!"dotplus", w!"uplus", w!"biguplus", w!"sqcup", w!"bigsqcup", w!"setminus", w!"smallsetminus",
    w!"triangle", w!"bigtriangleup", w!"iint", w!"iiint", w!"oint", w!"varinjlim", w!"varprojlim", w!"limsup", w!"liminf"]
  !ops.contains n || hasShape n ts || isValueName ts || (n == w!"sum" && hasShape w!"difference" ts) ||
    (withTop 0 (bodyOf ts)).any fun (t, top) => top && (match t.tok with | .cmd c => more.contains c | _ => false)

/-- `If the set $A$ is finite, then …`, `and the function $f$ is injective`: the noun before the formula that a clause is about says what
kind of object it is, and the clause is about the object (as the grammar reads `the function $f$ is continuous`). -/
def nounBefore (is : Items) : Step := (do
  let k ← (List.range is.length).find? fun k =>
    (is[k]?).any (·.key == w!"the") && (is[k + 1]?).any (·.isIn [w!"set", w!"function", w!"map", w!"interval", w!"number", w!"value", w!"distance",
      w!"length", w!"sum", w!"product", w!"quotient", w!"ratio", w!"difference", w!"integral", w!"limit", w!"norm", w!"quantity", w!"expression", w!"degree",
      w!"size", w!"cardinality", w!"maximum", w!"minimum", w!"supremum", w!"infimum", w!"union", w!"intersection"]) && (is[k + 2]?).any (·.isM) &&
    (is[k + 3]?).any (·.isIn [w!"is", w!"has", w!"contains", w!"satisfies", w!"divides", w!"equals", w!"converges", w!"diverges", w!"exceeds", w!"lies",
      w!"belongs", w!"does"]) &&
    (k == 0 || (is[k - 1]?).any (·.isIn beforeClause))
  -- (`the sum $ab$`: the noun says another thing than the formula)
  if !(match is[k + 1]?, is[k + 2]? with | some (.wd n _), some (.mt ts) => fitsNoun n ts | _, _ => true) then none
  some [is.take k ++ is.drop (k + 2)] : Option (List Items)).toList

/-- The letter that a formula begins with, `f` of `f(x)`, `a` of `a_n`. -/
def frontLetter (ts : List PTok) : Option Codes := match bodyOf ts with
  | t :: _ => match t.tok with
    | .mvar c => some [c]
    | .cmd n => if isLetterCmd n then some (Math.cmdKey n) else none
    | _ => none
  | [] => none

/-- The words by which a sentence calls its letters: `degree` for the `n` of `a polynomial of degree $n$`, `divisor` for the `d` of `every divisor $d$ of $n$` and of
`Let $d$ be a divisor of $n$`. The words after `the` speak of a letter that has its name already, but for `the quantity $q\coloneqq x^2$` and `the degree $d$
of $f$`. -/
def called (is : Items) : List (Codes × List Codes) :=
  let word (x : Item) : Bool := match x with
    | .wd w _ => !goesOn.contains w && !verbWords.contains w
    | .ot t => t.tok == .punct 45
    | _ => false
  let names (l : Items) : List Codes := l.filterMap fun x => match x with | .wd w _ => some w | _ => none
  let operator (d : List PTok) : List (List Codes) := (((Math.simplify (4 * d.length + 16) d).bind Grammar.readFormula).map Grammar.operatorNames).getD []
  -- (`We denote $\gcd(a,b)$ by $d$.`, `Let $d$ denote $\gcd(a,b)$.`: of two formulas one is the name of the other)
  let two : List (Nat × List PTok) := if !is.any (·.isIn [w!"denote", w!"denotes"]) then [] else
    let all := (List.range is.length).filterMap fun j => match (is[j]? : Option Item) with | some (.mt ts) => some (j, ts) | _ => none
    if all.length == 2 then all else []
  (List.range is.length).flatMap fun i => match (is[i]? : Option Item) with
    | some (.mt ts) => match frontLetter ts with
      | none => []
      | some v =>
        let back := (is.take i).reverse
        let ws := (back.takeWhile word).reverse
        let next := is.drop (i + 1)
        let new : Bool := !((back.drop ws.length).head?.any (·.key == w!"the")) || (bodyOf ts).any (·.tok == .cmd w!"coloneqq") ||
          next.head?.any (·.key == w!"of")
        let after := next.dropWhile (·.isIn [w!"be", w!"is", w!"are", w!"denote", w!"denotes"])
        let ws' := match after with
          | .wd a _ :: r => if [w!"the", w!"a", w!"an"].contains a then r.takeWhile word else []
          | _ => []
        -- (`$n,k\in\mathbb{N}$`: natural numbers, whatever the vocabulary takes for the least one)
        let natural : List Codes := match splitTop isRelTok (bodyOf ts) with
          | some (l, r, d) =>
            let set : List Tok := (d.map (·.tok)).filter fun (x : Tok) => x != .lbrace && x != .rbrace
            let next : Option Tok := (set.drop 2).head?
            if r.tok == .cmd w!"in" && set.take 2 == [.cmd w!"mathbb", .mvar 78] && (next == none || next == some (.msym 95) || next == some (.msym 44)) then
              (singles (formulaOf 0 l)).getD []
            else []
          | none => []
        -- (`$d=\gcd(a,b)$`, `$\sigma^2\coloneqq\operatorname{Var}(X)$`: the letter has the names of the operator)
        let value : List (List Codes) := match splitTop (fun t => t == .msym 61 || t == .cmd w!"coloneqq") (bodyOf ts) with
          | some (_, _, d) => operator d
          | none => (two.filter (·.1 != i)).flatMap fun (_, d) => operator (bodyOf d)
        (if new && !(names ws).isEmpty then [(v, names ws)] else []) ++ (if (names ws').isEmpty then [] else [(v, names ws')]) ++
          natural.map (·, [w!"natural", w!"number"]) ++ value.map (v, ·)
    | _ => []

/-- The letters of `$x$`, `$x,y$`, `$x$ and $y$`, `$x$, $y$ and $z$` at the front, with commas between them, and what follows. -/
def letterFront : Nat → Items → Option (List PTok × Items)
  | 0, _ => none
  | f + 1, is => match is with
    | .mt ts :: r =>
      if (singles ts).isNone then none else
      let more := (after [ph!", and", ph!"and", ph!","] r).bind (letterFront f)
      match more with
      | some (l, r') => some (bodyOf ts ++ ⟨.msym 44, posOf is, true⟩ :: l, r')
      | none => some (bodyOf ts, r)
    | _ => none

/-! ### Consecutive numbers

`two consecutive integers`: each is the one before plus one, in the order in which they are written. Odd or even ones are `2` apart, multiples of `$3$` are `3` apart
(`Grammar.consecutiveStep`, with a finding for other nouns). Where no noun follows, `$a$ and $b$ are consecutive`, the letters say what is meant. -/

/-- A word of a noun phrase: no verb, no word that begins another part of the sentence, none that only says how many objects there are. -/
def nounWord (x : Item) : Bool := match x with
  | .wd w _ => !(goesOn ++ verbWords ++ [w!"let", w!"suppose", w!"assume", w!"two", w!"three", w!"any", w!"all", w!"every", w!"some", w!"no", w!"given", w!"fixed"]).contains w
  | .ot t => t.tok == .punct 45
  | _ => false

/-- The noun phrase at the front: `odd integers`, `multiples of $3$`. -/
def nounFront (is : Items) : Items :=
  let ws := is.takeWhile nounWord
  ws ++ match is.drop ws.length with
    | p :: .mt ts :: _ => if !ws.isEmpty && p.isIn [w!"of", w!"in"] then [p, .mt ts] else []
    | _ => []

/-- `Grammar.consecutiveStep` of the words of a noun phrase. -/
def stepOfWords (is : Items) : Option Nat :=
  let ts := flat is
  (Grammar.chunks (ts.length + 1) ts []).bind fun cs => Grammar.consecutiveStep (Grammar.collectiveWords 8 cs).1

/-- The sides of a chain, and its signs: `a`, `b`, `c` and `>`, `>` of `a>b>c`. -/
def chainSides : Nat → List PTok → List (List PTok) × List Tok
  | 0, b => ([b], [])
  | f + 1, b => match splitTop isRelTok b with
    | some (l, r, d) => let (ps, rs) := chainSides f d; (l :: ps, r.tok :: rs)
    | none => ([b], [])

/-- `Let $a>b$ be consecutive integers.`: `$b<a$`, for each is the one before plus one. `successive integers`: `consecutive integers`. -/
def consecutiveWords (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  let about (i : Nat) : Bool := has [w!"consecutive", w!"successive"] (((is.take i).reverse).takeWhile nounWord) || match is.drop (i + 1) with
    | v :: r => v.isIn [w!"be", w!"are"] && has [w!"consecutive", w!"successive"] (r.takeWhile fun x => nounWord x || x.isIn [w!"two", w!"three", w!"and"])
    | [] => false
  let flip : List (Tok × Tok) := [(.msym 62, .msym 60), (.cmd w!"ge", .cmd w!"le"), (.cmd w!"geq", .cmd w!"leq"), (.cmd w!"geqslant", .cmd w!"leqslant")]
  let is' := (List.range is.length).flatMap fun i => match (is[i]? : Option Item) with
    | some (.mt ts) =>
      let (ps, rs) := chainSides (ts.length + 1) (bodyOf ts)
      if rs.isEmpty || !(rs.all fun t => (flip.lookup t).isSome) || !(ps.all fun p => (single (formulaOf 0 p)).isSome) || !about i then [.mt ts] else
      let p := (Item.mt ts).pos
      let signs : List (List PTok) := rs.reverse.map fun t => [⟨(flip.lookup t).getD t, p, true⟩]
      [fm p ((ps.reverse.zip (signs ++ [[]])).flatMap fun (a, s) => a ++ s)]
    | some x =>
      let np := nounFront (is.drop (i + 1))
      if x.isIn [w!"successive"] && has [w!"integers", w!"numbers", w!"multiples"] np && (stepOfWords np).isSome then say x.pos [w!"consecutive"] else [x]
    | none => []
  if is' == is then toks else flat is' ++ toks.drop body.length

/-- What the pieces say of their letters: each list of letters with the words before it (`odd integers $a$ and $b$`), with those behind it (`$a$ and $b$ are odd`), and
with its set (`$a,b\in A$`). -/
def saidOfLetters : Nat → Items → Items → List (List Codes × Items)
  | 0, _, _ => []
  | f + 1, back, is => if is.isEmpty then [] else
    let (vs, rest) : List Codes × Items := match letterFront (is.length + 1) is, is with
      | some (l, r), _ => (letters (formulaOf 0 l), r)
      | none, .mt ts :: r => (letters ts, r)
      | none, is => ([], is.drop 1)
    let behind : Items := match rest with
      | v :: r => if v.isIn [w!"be", w!"are", w!"is"] then nounFront r else []
      | [] => []
    let set : List (List Codes × Items) := match is.head? with
      | some (.mt ts) => match introOf ts with
        | some (ns, 1, d) => [(ns.flatMap letters, say 0 ph!"elements of" ++ [fm 0 d])]
        | _ => []
      | _ => []
    (if vs.isEmpty then [] else [(vs, (back.takeWhile nounWord).reverse), (vs, behind)]) ++ set ++
      saidOfLetters f ((is.take (is.length - rest.length)).reverse ++ back) rest

/-- The letters that the word `consecutive` at the place `i` is about, in their order: of `$a$ and $b$ are [odd and] consecutive [integers]` and of `consecutive integers
$a$ and $b$`. With them the sentence without the words between the verb and it, where no noun follows. -/
def consecutiveAt (is : Items) (i : Nat) : List Codes × Option Items :=
  let next := is.drop (i + 1)
  let beside : List Codes := [w!"odd", w!"even", w!"positive", w!"negative", w!"nonnegative", w!"nonpositive", w!"non", w!"two", w!"three", w!"and", [44], [45]]
  let list (is : Items) : List Codes := is.flatMap fun y => match y with | .mt ts => (singles ts).getD ((frontLetter ts).toList) | _ => []
  let back := (is.take i).reverse.dropWhile (·.isIn beside)
  let vs := if !(back.head?).any (·.isIn [w!"are", w!"be"]) then [] else
    list (((back.drop 1).dropWhile (·.isIn [w!"that", w!"which"])).takeWhile fun y => y.isIn [w!"and", [44]] || (match y with | .mt ts => (singles ts).isSome || (listed ts).isSome | _ => false)).reverse
  if vs.isEmpty then (((letterFront (is.length + 1) (next.drop (next.takeWhile nounWord).length)).map fun x => letters (formulaOf 0 x.1)).getD [], none) else
  (vs, if (next.head?).any nounWord then none else some (back.reverse ++ is.drop i))

/-- The places of the word `consecutive`. -/
def consecutivePlaces (is : Items) : List Nat := (List.range is.length).filter fun i => (is[i]?).any (·.isIn [w!"consecutive"])

/-- The sentence without what follows `then`, or the last comma where it begins with `If` or `For`: what is claimed. -/
def givenPart (is : Items) : Items := match cut [ph!"then"] is with
  | some (a, _, _) => a
  | none => if has [w!"if", w!"for", w!"whenever", w!"when"] (is.take 1) then ((is.reverse.dropWhile fun x => x.key != [44]).drop 1).reverse else is

/-- `Let $p$ and $q$ be consecutive primes.`: `Let $p<q$ be primes such that no prime $r$ satisfies $p<r<q$.`, and `If $a$ and $b$ are consecutive zeros of $f$, …`: `If $a$ and
$b$ are zeros of $f$ with $a<b$ and no zero $c$ of $f$ satisfies $a<c<b$, …`. Numbers of a kind that are no fixed step apart. `used`: the letters in force. -/
def consecutiveOfKind (used : List Codes) (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  let found : Option Items := do
    let [i] := consecutivePlaces is | none
    let np := nounFront (is.drop (i + 1))
    let rest := is.drop (i + 1 + np.length)
    let ws := np.takeWhile nounWord
    let comp := np.drop ws.length
    let last :: adjs := ws.reverse | none
    let kind : Bool := last.isIn [w!"primes", w!"squares", w!"cubes", w!"divisors", w!"multiples", w!"zeros", w!"zeroes", w!"roots"] ||
      (last.isIn [w!"numbers"] && (adjs.head?).any (·.isIn [w!"prime", w!"composite"])) ||
      (last.isIn [w!"elements", w!"members"] && comp.any fun x => match x with | .mt ts => (single ts).isSome | _ => false)
    if !kind || (stepOfWords np).isSome then none
    let one ← if last.isIn [w!"zeroes"] then some w!"zero" else Grammar.DefForm.singular last.key
    let v :: back := (is.take i).reverse.dropWhile (·.isIn [w!"two"]) | none
    let alone (ts : List PTok) : Bool := (single (formulaOf 0 ts)).isSome
    let (x, y, front) : List PTok × List PTok × Items ← match back with
      | .mt b :: a :: .mt c :: f => if a.isIn [w!"and"] && alone (bodyOf b) && alone (bodyOf c) then some (bodyOf c, bodyOf b, f) else none
      | .mt ts :: f => match splitTop (fun t => t == .msym 44 || t == .msym 60) (bodyOf ts) with
        | some (a, _, b) => if alone a && alone b then some (a, b, f) else none
        | none => none
      | _ => none
    -- (two letters, and no list that goes on before them)
    if !(front.head?).any (·.isIn [w!"let", w!"that", w!"if", w!"suppose", w!"assume", w!"whenever"]) then none
    let z ← ([w!"r", w!"s", w!"t", w!"c", w!"d", w!"u", w!"z"] : List Codes).find? (!(used ++ lettersIn is).contains ·)
    let p := v.pos
    let lt : PTok := ⟨.msym 60, p, true⟩
    let zs : List PTok := z.map fun c => ⟨.mvar c, p, true⟩
    let between := say p [w!"no"] ++ adjs.reverse ++ say p [one] ++ [fm p zs] ++ comp ++ say p [w!"satisfies"] ++ [fm p (x ++ lt :: zs ++ lt :: y)]
    if v.isIn [w!"be"] && rest.isEmpty then some (front.reverse ++ [fm p (x ++ lt :: y), v] ++ np ++ say p ph!"such that" ++ between)
    else if v.isIn [w!"are"] && has [w!"if", w!"suppose", w!"assume", w!"whenever"] (is.take 2) && (rest.isEmpty || starts [[44]] rest || starts ph!"then" rest) then
      some (front.reverse ++ [fm p x] ++ say p [w!"and"] ++ [fm p y, v] ++ np ++ say p [w!"with"] ++ [fm p (x ++ lt :: y)] ++ say p [w!"and"] ++ between ++ rest)
    else none
  match found with
  | some is' => flat is' ++ toks.drop body.length
  | none => toks

/-- `Suppose that $a$ and $b$ are consecutive.` where the letters are more than integers, or none: is the next integer meant, or the next one of this kind? `more v`:
whether that is so of the letter `v` in force. -/
def consecutiveIssue (more : Codes → Bool) (is : Items) : Option Codes := (consecutivePlaces is).findSome? fun i => do
  let (vs, some is) := consecutiveAt is i | none
  let is := if has [w!"consecutive"] (givenPart is) then givenPart is else is
  let said := (saidOfLetters (is.length + 1) [] is).filter fun (_, ws) => !ws.isEmpty && !has [w!"consecutive"] ws && stepOfWords ws != some 1
  if !vs.all fun v => more v || said.any (·.1.contains v) then none
  some w!"`consecutive` alone does not say here whether the next integer is meant or the next number of this kind: write the noun with it ($a$ and $b$ are consecutive integers, $a$ and $b$ are consecutive odd integers)"

/-- The letters that the sentence introduces with a noun or a set, `Let $a$ and $b$ be odd integers.`: they are others than those before. -/
def introducedWithNoun (is : Items) : List Codes :=
  let noun : Bool := match is.dropWhile (!·.isIn [w!"be"]) with
    | _ :: r => (r.head?).any (·.isIn [w!"a", w!"an"]) || (r.takeWhile nounWord).any fun x => (Grammar.DefForm.singular x.key).isSome
    | [] => false
  let set : Bool := is.any fun x => match x with | .mt ts => (introOf ts).any (·.2.1 == 1) | _ => false
  if starts [w!"let"] is && (noun || set) then letLetters is else []

/-- A condition that no consecutive numbers fulfil, in the order in which they are written: the later one is not greater (`Let $a$ and $b$ be consecutive integers
with $a>b$.`), or both of them are odd, or even (`Suppose that $a$ and $b$ are odd.` after `Let $a$ and $b$ be consecutive integers.`). `pairs`: the numbers of
the sentences before, with their distance. `parity`: `odd` or `even`, where these sentences say so of a letter. -/
def contraryStep (pairs : List (Codes × Codes × Nat)) (parity : Codes → List Codes) (is : Items) : Option Codes := do
  let rec all (k : Nat) : List Codes → List (Codes × Codes × Nat)
    | [] => []
    | v :: vs => (vs.zipIdx.map fun (w, j) => (v, w, (j + 1) * k)) ++ all k vs
  let given := givenPart is
  let anew := introducedWithNoun is
  let pairs := (pairs.filter fun p => !anew.contains p.1 && !anew.contains p.2.1) ++ (consecutivePlaces given).flatMap fun i =>
    let np := nounFront (given.drop (i + 1))
    all (if np.isEmpty then 0 else (stepOfWords np).getD 0) (consecutiveAt given i).1
  -- (one of several conditions says nothing of the others)
  if pairs.isEmpty || has [w!"or"] given then none
  let said := (saidOfLetters (given.length + 1) [] given).filter fun (_, ws) => !has [w!"consecutive", w!"not"] ws
  -- (`There are no consecutive integers $a$ and $b$ such that $a$ and $b$ are odd.`)
  let both := if has [w!"no"] given then none else pairs.findSome? fun (a, b, k) => if k % 2 == 0 then none else [w!"odd", w!"even"].findSome? fun p =>
    let isSo (v : Codes) : Bool := (parity v).contains p || said.any fun (vs, ws) => vs.contains v && has [p] ws
    if isSo a && isSo b then some (a, b, k, p) else none
  if let some (a, b, k, p) := both then
    some (w!"the text says that $" ++ b ++ w!"$ is $" ++ a ++ w!"+" ++ (Nat.toDigits 10 k).map Char.toNat ++ w!"$ (consecutive numbers) and that both of them are " ++ p ++ w!", and no numbers are so: write `consecutive " ++ p ++
      w!" integers` where they are $2$ apart")
  else
  let (a, b) ← given.findSome? fun x => match x with
    | .mt ts =>
      let (ps, rs) := chainSides (ts.length + 1) (bodyOf ts)
      (ps.zip (rs.zip (ps.drop 1))).findSome? fun (l, t, r) => do
        let l ← single (formulaOf 0 l)
        let r ← single (formulaOf 0 r)
        let later (a b : Codes) : Bool := pairs.any fun p => p.1 == a && p.2.1 == b
        if (isGe t || t == .msym 62) && later l r then some (l, r) else if (isLe t || t == .msym 60) && later r l then some (r, l) else none
    | _ => none
  some (w!"the text says that $" ++ b ++ w!"$ is greater than $" ++ a ++ w!"$ (consecutive numbers are read in the order in which they are written), and this condition says the contrary: write $" ++
    b ++ w!"$ before $" ++ a ++ w!"$ (Let $" ++ b ++ w!"$ and $" ++ a ++ w!"$ be consecutive integers)")

/-- Nouns that say nothing of an object beside the set that it is an element of (`a point $c\in[0,1]$`), with their plurals. -/
def memberNouns : List (Codes × Codes) := [(w!"point", w!"points"), (w!"element", w!"elements"), (w!"member", w!"members"), (w!"value", w!"values"),
  (w!"number", w!"numbers"), (w!"index", w!"indices"), (w!"time", w!"times"), (w!"parameter", w!"parameters"), (w!"constant", w!"constants"),
  (w!"scalar", w!"scalars"), (w!"object", w!"objects"), (w!"vector", w!"vectors"), (w!"coordinate", w!"coordinates"), (w!"argument", w!"arguments"),
  (w!"level", w!"levels"), (w!"state", w!"states"), (w!"position", w!"positions"), (w!"instant", w!"instants"), (w!"threshold", w!"thresholds"),
  (w!"exponent", w!"exponents")]

/-- The words right before such a noun: with another word there it is a term of its own (`a fixed point`, `a critical value`). -/
def beforeMember : List Codes := [w!"a", w!"an", w!"every", w!"each", w!"any", w!"all", w!"some", w!"no", w!"one", w!"two", w!"three", w!"four", w!"many",
  w!"distinct", w!"different", w!"arbitrary", w!"given", w!"unique", w!"single", w!"are", w!"be", w!"exist", w!"for"]

/-- `There is a point $c\in[0,1]$ such that …`, `for every index $i\in I$`, `Let $x$ be a point of $A$`, `a point $x$ in $A$`: an element of the
set. The noun is `element`, or it is left out with its article (`There is $c\in[0,1]$ such that …`). The reading with the noun of the
vocabulary, a point of the plane, comes first. -/
def memberStep (is : Items) : Step :=
  let plural (w : Codes) : Option Bool := if memberNouns.any (·.1 == w) then some false else if memberNouns.any (·.2 == w) then some true else none
  let inSet (p : Nat) : PTok := ⟨.cmd w!"in", p, true⟩
  let element (p : Nat) (acc : Items) (many : Bool) : Items :=
    say p [if many then w!"elements" else w!"element"] ++ (match acc with
      | .wd a q :: t => if a == w!"a" then .wd w!"an" { q with tok := .word (match q.tok with | .word (65 :: _) => w!"An" | _ => w!"an") } :: t else acc
      | _ => acc)
  let without (acc : Items) : Items := match acc with
    | .wd a _ :: t => if a == w!"a" || a == w!"an" then t else acc
    | _ => acc
  let rec go (drop : Bool) : Nat → Items → Items → Bool → Items × Bool
    | 0, is, acc, ch => (acc.reverse ++ is, ch)
    | _ + 1, [], acc, ch => (acc.reverse, ch)
    | f + 1, i :: r, acc, ch =>
      match i with
      | .wd w tok =>
        match plural w with
        | none => go drop f r (i :: acc) ch
        | some many =>
          if !acc.head?.any (·.isIn beforeMember) then go drop f r (i :: acc) ch else
          let isElement : Bool := w == w!"element" || w == w!"elements"
          let isPoint : Bool := [w!"point", w!"points", w!"member", w!"members"].contains w
          -- the membership after the noun, and what follows
          let mem : Option (List PTok × Items) := match r with
            | .mt ts :: r' =>
              if (splitTop (· == .cmd w!"in") (bodyOf ts)).isSome then some (ts, r') else
              (match r' with
              | .wd p _ :: .mt set :: r'' =>
                if !isElement && [w!"of", w!"in", w!"from"].contains p && ((singles ts).isSome || (listed ts).isSome) && !hasTopRel set then
                  some (formulaOf tok.pos (bodyOf ts ++ [inSet tok.pos] ++ bodyOf set), r'') else none
              -- (`numbers $x$ and $y$ in $S$`)
              | _ => match letterFront (r.length + 1) r with
                | some (xs, .wd p _ :: .mt set :: r'') =>
                  if !isElement && many && p == w!"in" && !hasTopRel set then some (formulaOf tok.pos (xs ++ [inSet tok.pos] ++ bodyOf set), r'') else none
                | _ => none)
            | _ => none
          match mem with
          | some (ts, r') => go drop f r' (.mt ts :: (if drop then without acc else element tok.pos acc many)) true
          | none =>
            -- (`Let $x$ be a point of $A$`, `a number in $A$`)
            (match r with
            | .wd p q :: .mt set :: _ =>
              if ((p == w!"of" && isPoint) || (p == w!"in" && !isElement)) && !hasTopRel set then
                go drop f (r.drop 1) (.wd w!"of" { q with tok := .word w!"of" } :: element tok.pos acc many) true
              else go drop f r (i :: acc) ch
            | _ => go drop f r (i :: acc) ch)
      | _ => go drop f r (i :: acc) ch
  let out (drop : Bool) : List Items := match go drop (is.length + 1) is [] false with
    | (r, true) => [r]
    | _ => []
  (out false ++ out true).map ([·])

/-- The names as the subject of a clause: `$x$`, `$x$ and $y$`, `$x$, $y$ and $z$`. -/
def subjectOf (p : Nat) (ns : List (List PTok)) : Items :=
  let rec go : List (List PTok) → Items
    | [] => []
    | [x] => [fm p x]
    | [x, y] => [fm p x] ++ say p ph!"and" ++ [fm p y]
    | x :: r => [fm p x] ++ say p ph!"," ++ go r
  go ns

/-- The nouns of numbers. -/
def numberNouns : List Codes := [w!"number", w!"numbers", w!"integer", w!"integers", w!"prime", w!"primes"]

/-- `for every real number $x\in[0,1]$`, `there is a real number $x$ in $[0,1]$`, `Let $n\in A$ be an integer.`: the noun says what kind of number it
is, and the membership is a condition on it, `for every real number $x$ with $x\in[0,1]$`, `Let $n$ be an integer with $n\in A$.` -/
def numberStep (is : Items) : Step :=
  let name (p : Nat) (ts : List PTok) : Option Item := match introOf ts with
    | some (ns, 1, d) => if hasTopRel d then none else some (fm p (ns.intersperse [⟨.msym 44, p, true⟩]).flatten)
    | _ => none
  -- (`with` once: `with $x\in[0,1]$ and $x\neq0$`)
  let joined (r : Items) : Items := match r with | .wd w q :: r' => if w == w!"with" then .wd w!"and" { q with tok := .word w!"and" } :: r' else r | _ => r
  let rec go : Nat → Items → Items → Bool → Items × Bool
    | 0, is, acc, ch => (acc.reverse ++ is, ch)
    | _ + 1, [], acc, ch => (acc.reverse, ch)
    | f + 1, i :: r, acc, ch =>
      let x? : Option Item := match i with
        | .mt ts => if acc.head?.any (·.isIn numberNouns) then name i.pos ts else none
        | _ => none
      -- (`a real number $x$ in $S$`)
      let inSet : Option (Item × Items) := match i, r with
        | .mt ts, .wd p _ :: .mt set :: r' => if acc.head?.any (·.isIn numberNouns) && p == w!"in" && (singles ts).isSome && !hasTopRel set then
            some (fm i.pos (bodyOf ts ++ [⟨.cmd w!"in", i.pos, true⟩] ++ bodyOf set), r') else none
        | _, _ => none
      match x?, inSet with
      | some x, _ => go f (joined r) (i :: (say i.pos ph!"with").reverse ++ x :: acc) true
      | none, some (m, r') => go f (joined r') (m :: (say i.pos ph!"with").reverse ++ i :: acc) true
      | none, none => go f r (i :: acc) ch
  let named : Step := match go (is.length + 1) is [] false with
    | (r, true) => [[r]]
    | _ => []
  let after : Step := (do
    let .wd l lt :: .mt ts :: .wd b bt :: r := is | none
    if l != w!"let" || b != w!"be" then none
    let np := r.takeWhile fun x => match x with | .wd w _ => !goesOn.contains w || w == w!"a" || w == w!"an" | _ => false
    if !np.getLast?.any (·.isIn numberNouns) then none
    let x ← name (posOf is) ts
    some [[.wd l lt, x, .wd b bt] ++ np ++ say (posOf is) ph!"with" ++ [.mt ts] ++ joined (r.drop np.length)] : Option (List Items)).toList
  named ++ after

/-- The place of the `be` after a formula of a `let` whose words after it are no noun phrase. -/
def predicateAt (is : Items) : Option Nat :=
  (List.range is.length).find? fun b => (is[b]?).any (·.key == w!"be") && b ≥ 1 && (is[b - 1]?).any (·.isM) &&
    (is[b + 1]?).any fun x => match x with | .wd w _ => !Grammar.ownPredicate.contains w | _ => false

/-- `Let $x\in G$ and $y\in G$ be central.`: `Let $x\in G$. Let $y\in G$. Suppose that $x$ and $y$ are central.` What stands after `be` is said
of all the objects that the `let` introduces the same way: of all subsets, of all maps, and of all elements of one set. Of elements of different sets
(`Let $x\in\mathbb{R}$ and $n\in\mathbb{N}$ be odd.`) it is not clear whether it is said of both, and the sentence is not read.
`none` where the sentence is not of this form. -/
def sharedStep (is : Items) : Option Step := do
  let b ← predicateAt is
  let isSep (i : Item) : Bool := i.key == [44] || i.key == w!"and"
  let run := (is.take b).reverse.takeWhile fun i => i.isM || isSep i
  let objs := run.reverse.filterMap fun i => match i with | .mt ts => some ts | _ => none
  let last ← objs.getLast?
  let (_, k, d) ← introOf last
  if k == 3 || objs.length < 2 then none
  let same := objs.dropLast.filterMap fun ts => match introOf ts with | some (ns, k', d') => if k' == k then some (ns, d') else none | none => none
  if same.isEmpty then none
  let p := posOf is
  let start := b - run.length
  let start := start + ((is.drop start).takeWhile isSep).length
  let rest := is.drop (b + 1)
  -- (a plural noun is said of all)
  let plural : Bool := match rest.getLast? with
    | some (.wd w _) => w.getLast? == some 115 && w.drop (w.length - 2) != w!"us" && w.drop (w.length - 2) != w!"ss"
    | _ => false
  -- (`be continuous and bounded`: the words after `and` are adjectives too)
  let more : Bool := has [[44], [59], w!"let"] rest || (has [w!"and"] rest && rest.any (·.isM))
  if k == 4 && more then none
  if !(k ≥ 2 || plural || same.all fun (_, d') => d'.map (·.tok) == d.map (·.tok)) || more then some [] else
  let (names, _, _) ← introOf last
  let before := (is.take start).reverse.dropWhile isSep
  some [(if before.length ≤ 1 then [] else [before.reverse]) ++ (objs.map fun ts => say p ph!"let" ++ [.mt ts]) ++
    [say p ph!"suppose that" ++ subjectOf p (same.flatMap (·.1) ++ names) ++ say p ph!"are" ++ rest]]

/-- The finding about a sentence in which the words after `be` may be said of the last object alone (`sharedStep`). -/
def unclearPredicate (toks : List PTok) : Option Unclear :=
  let is := items (sentenceBody toks)
  match sharedStep is, predicateAt is with
  | some [], some b =>
    let last := is.drop (b - 1)
    some ⟨w!"what `be` says may be said of all the objects before it or of the last one alone: write a `let` for each (Let $x\\in A$, and let $n\\in B$ be odd), or say it of both (Suppose that $x$ and $n$ are odd)",
      [flat (say (posOf last) ph!"let" ++ last) ++ [period (posOf last)]]⟩
  | _, _ => none

/-- `Let $f,g\colon A\to B$.`: `Let $f\colon A\to B$. Let $g\colon A\to B$.` -/
def eachMap (p : Nat) (ts : List PTok) : List Items :=
  match introOf ts with
  | some (ns, 4, d) => ns.map fun n => say p ph!"let" ++ [fm p (n ++ [⟨.msym 58, p, true⟩] ++ d)]
  | _ => [say p ph!"let" ++ [.mt ts]]

/-- `Let $f,g\colon A\to B$.`: a sentence for each map (`eachMap`). -/
def mapsLet (is : Items) : Step := match is with
  | [.wd l _, .mt ts] => if l == w!"let" && (introOf ts).any (fun (ns, k, _) => k == 4 && ns.length ≥ 2) then [eachMap (posOf is) ts] else []
  | _ => []

/-- `Let $x,y\in G$ be central.`: `Let $x,y\in G$. Suppose that $x$ and $y$ are central.` Also `Let $f,g\colon A\to B$ be continuous and
bounded.` -/
def severalStep (is : Items) : Step := (do
  let .wd l _ :: .mt ts :: .wd b _ :: .wd w q :: r := is | none
  if l != w!"let" || b != w!"be" || Grammar.ownPredicate.contains w || has [[44], [59], w!"let"] r || (has [w!"and"] r && r.any (·.isM)) then none
  let (ns, _, _) ← introOf ts
  if ns.length < 2 then none
  let p := posOf is
  some (eachMap p ts ++ [say p ph!"suppose that" ++ subjectOf p ns ++ say p ph!"are" ++ .wd w q :: r]) : Option (List Items)).toList

/-- `Let $A\subseteq B\subseteq X$.`, `Let $x\in A\subseteq X$.`, where the sentence introduces the middle set too: `Let $B\subseteq X$. Let
$A\subseteq B$.` -/
def chainStep (c : Ctx) (is : Items) : Step := (do
  let .wd l _ :: .mt ts :: r := is | none
  if l != w!"let" then none
  let (_, k, d) ← introOf ts
  if k ≥ 3 then none
  let (mid, k', _) ← introOf (formulaOf 0 d)
  let [m] := mid | none
  if k' != 2 || !((listed (formulaOf 0 m)).getD []).all (!c.avoid.contains ·) || ((listed (formulaOf 0 m)).getD []).isEmpty then none
  let p := posOf is
  let b := bodyOf ts
  some [say p ph!"let" ++ [fm p d], say p ph!"let" ++ [fm p (b.take (b.length - d.length + m.length))] ++ r] : Option (List Items)).toList

/-- The terms of a chain of relations. -/
def chainTerms : Nat → List PTok → List (List PTok)
  | 0, b => [b]
  | f + 1, b => match splitTop isRelTok b with
    | some (l, _, r) => l :: chainTerms f r
    | none => [b]

/-! ### Number words -/

/-- The number words that count the letters of a phrase. -/
def numberWords : List (Codes × Nat) := [(w!"two", 2), (w!"three", 3), (w!"four", 4), (w!"five", 5), (w!"six", 6)]

/-- How many objects a formula names, `$a$`, `$a,b,c$`, `$x,y\in A$`, `$x_1,\dots,x_4$`, `$f,g\colon A\to B$`, `$(a_n)$`, `$x,y>0$`, `$a<b$`, and
whether that is certain: in an order of several letters one may be an old one. -/
def namedIn (ts : List PTok) : Option (Nat × Bool) :=
  let rec parts : Nat → List PTok → List (List PTok)
    | 0, l => [l]
    | f + 1, l => match splitTop (· == .msym 44) l with
      | some (x, _, r) => x :: parts f r
      | none => [l]
  let name (x : List PTok) : Bool := !isDots x && ((listed (formulaOf 0 x)).isSome || (sequenceLetter (formulaOf 0 x)).isSome)
  -- (the number below a name, `4` of `x_4`)
  let index (x : List PTok) : Option Nat := match x with
    | [_, s, d] => (match s.tok, d.tok with | .msym 95, .mnum n => some n | _, _ => none)
    | _ => none
  let count (l : List PTok) : Option Nat :=
    let ps := parts (l.length + 1) l
    let a := ps.takeWhile name
    match ps.drop a.length, a.head? >>= index with
    | [], _ => if a.isEmpty then none else some a.length
    | [d, z], some i => (index z).bind fun j => if isDots d && name z && i ≤ j then some (j + 1 - i) else none
    | _, _ => none
  let b := bodyOf ts
  match splitTop (fun t => isRelTok t || t == .msym 58 || t == .cmd w!"colon") b with
  | none => (count b).map (·, true)
  | some (l, r, _) =>
    if r.tok == .msym 58 || [w!"colon", w!"in", w!"subseteq", w!"subset", w!"subsetneq"].any (r.tok == .cmd ·) then (count l).map (·, true)
    else if (relsOf ts).all fun t => isBound t || t == .cmd w!"ne" || t == .cmd w!"neq" then
      let ns := (chainTerms (b.length + 1) b).filterMap count
      if ns.isEmpty then none else some (ns.foldl (· + ·) 0, ns.length == 1)
    else none

/-- How many objects the formulas of a list name, and whether that is certain. -/
def namedInAll (l : List (List PTok)) : Option (Nat × Bool) :=
  if l.isEmpty then none else (l.mapM namedIn).map fun ns => (ns.foldl (fun k (x : Nat × Bool) => k + x.1) 0, ns.all (·.2))

/-- The formulas of the list `$a$, $b$ and $c$` at the start of the pieces, and whether it ends with `and` and a formula. -/
def formulaList : Nat → Items → List (List PTok) × Bool
  | f + 1, .mt a :: .ot c :: r =>
    if c.tok != .punct 44 then ([a], false) else
    match r with
    | .wd w _ :: .mt b :: _ => if w == w!"and" then ([a, b], true) else ([a], false)
    | .mt _ :: _ => let (l, e) := formulaList f r; (a :: l, e)
    | _ => ([a], false)
  | _, .mt a :: .wd w _ :: .mt b :: _ => if w == w!"and" then ([a, b], true) else ([a], false)
  | _, .mt a :: _ => ([a], false)
  | _, _ => ([], false)

/-- `Then the sets $A$ and $B$ are disjoint`: as `nounBefore`, of several objects. -/
def nounsBeforeList (is : Items) : Step := (do
  let k ← (List.range is.length).find? fun k =>
    (is[k]?).any (·.key == w!"the") && (is[k + 1]?).any (·.isIn [w!"sets", w!"functions", w!"maps", w!"intervals", w!"numbers", w!"values",
      w!"quantities", w!"expressions", w!"sums", w!"products", w!"norms"]) && (is[k + 2]?).any (·.isM) &&
    (k == 0 || (is[k - 1]?).any (·.isIn beforeClause))
  let r := is.drop (k + 2)
  let (l, ended) := formulaList (r.length + 1) r
  let list := r.takeWhile fun x => x.isM || x.key == [44] || x.key == w!"and"
  if !ended || l.length < 2 || (list.filter (·.isM)).length != l.length then none
  if !(r[list.length]?).any (·.isIn [w!"are", w!"have", w!"satisfy", w!"coincide", w!"intersect"]) then none
  let one : Codes := if (is[k + 1]?).any (·.key == w!"sums") then w!"sum" else if (is[k + 1]?).any (·.key == w!"products") then w!"product" else []
  if list.any fun x => match x with | .mt ts => !fitsNoun one ts | _ => false then none
  some [is.take k ++ r] : Option (List Items)).toList

/-- The formulas of the list `$a$, $b$ and $c$` that ends before a verb (`before`: the pieces before the verb, the last one first), and what stands
before the list. -/
def listBefore (before : Items) : List (List PTok) × Items :=
  let rec more : Nat → List (List PTok) → Items → List (List PTok) × Items
    | 0, acc, r => (acc, r)
    | f + 1, acc, r => match r with
      | .ot c :: .mt a :: r' => if c.tok == .punct 44 then more f (a :: acc) r' else (acc, r)
      | _ => (acc, r)
  match before with
  | .mt z :: .wd w t :: .ot c :: .mt y :: r =>
    if w == w!"and" && c.tok == .punct 44 then more (r.length + 1) [y, z] r else ([z], .wd w t :: .ot c :: .mt y :: r)
  | .mt z :: .wd w t :: .mt y :: r => if w == w!"and" then more (r.length + 1) [y, z] r else ([z], .wd w t :: .mt y :: r)
  | .mt z :: r => more (r.length + 1) [z] r
  | r => ([], r)

/-- The number of the objects in the list before `be` (`is`: the pieces up to the verb). -/
def countBefore (is : Items) : Option Nat := (namedInAll (listBefore is.reverse).1).map (·.1)

/-- The words of a noun phrase up to its letters, `real numbers` of `real numbers $a$ and $b$`: they end with a plural noun. -/
def nounsBefore (r : Items) : Option Items := do
  let ws := r.takeWhile fun x => match x with | .wd v _ => !goesOn.contains v && !verbWords.contains v && v != w!"than" | .ot t => t.tok == .punct 45 | _ => false
  let .wd l _ ← ws.getLast? | none
  if ws.length > 6 || (Grammar.DefForm.singular l).isNone || !(r[ws.length]?).any (·.isM) then none else some ws

/-- A number word that does not agree with the letters it counts, `let $a$ and $b$ be three integers`, `for any two numbers $x$, $y$ and $z$`, and the number
of these letters. -/
def miscounted (is : Items) : Option (Codes × Nat) :=
  (List.range is.length).findSome? fun i => do
    let .wd w _ ← is[i]? | none
    let n ← numberWords.lookup w
    let r := is.drop (i + 1)
    -- (`two-dimensional`, `two of them`, `two times $a$`, `two pairs $a,b$ and $c,d$`)
    if r.head?.any (·.isIn [[45], w!"of", w!"more", w!"times"]) then none
    if has [w!"pairs", w!"couples", w!"triples", w!"tuples", w!"copies", w!"times", w!"families", w!"systems"] (r.takeWhile (!·.isM)) then none
    -- (a formula of the list with a comma or a relation may end the phrase before the rest)
    let ends (t : List PTok) : Bool := hasTopRel (bodyOf t) || (splitTop (· == .msym 44) (bodyOf t)).isSome
    let wrong (l : List (List PTok)) (part : Nat → List (List PTok)) (stop : Nat → Bool) : Option (Codes × Nat) := do
      let (k, sure) ← namedInAll l
      if !sure || k < 2 || k == n || (List.range l.length).any fun j => j > 0 && stop j && (namedInAll (part j)).any (·.1 == n) then none
      some (w, k)
    let before := (is.take i).reverse
    let before := (after [ph!"the"] before).getD before
    let (l, b') := listBefore ((after [ph!"be", ph!"are"] before).getD [])
    if l.isEmpty then
      let ws ← nounsBefore r
      let (l, closed) := formulaList (r.length + 1) (r.drop ws.length)
      if !closed && l.length > 1 then none
      wrong l (l.take ·) fun j => (l[j - 1]?).any ends
    else
      if !(b'.isEmpty || b'.head?.any (·.isIn [w!"let", w!"if", w!"that", w!"suppose", w!"assume", w!"whenever", w!"where", w!"and", w!"then", [44]])) then none
      wrong l (l.drop ·) fun j => (l[j - 1]?).any ends

/-- The finding about a number word: it does not agree with the letters, or `there are two integers $a$ and $b$` leaves open whether they are distinct. -/
def countIssue (toks : List PTok) : Option Codes :=
  let is := items (sentenceBody toks)
  match miscounted is with
  | some (w, k) => some (w!"the number word `" ++ w ++ w!"` does not agree with the letters that it counts" ++ (if k < 10 then w!" (there are " ++ [48 + k] ++ w!")" else []) ++
      w!": correct the number or the letters")
  | none => do
    let (_, _, r) ← cut [ph!"there are", ph!"there exist"] is
    let .wd w _ :: r := r | none
    let n ← numberWords.lookup w
    let ws ← nounsBefore r
    if has [w!"distinct", w!"different", w!"disjoint", w!"consecutive"] ws then none
    let (k, _) ← namedInAll (formulaList (r.length + 1) (r.drop ws.length)).1
    if k != n then none
    let noun := ((ws.map (·.key)).intersperse [32]).flatten
    some (w!"`" ++ w ++ w!" " ++ noun ++ w!"` may say that they are different from each other: write `" ++ w ++ w!" distinct " ++ noun ++ w!"`, or leave out `" ++ w ++ w!"`")

/-- The finding about a range behind `not`. `$f(x)$ is not zero for every $x\in A$` can say of each `x` that `f(x)` is not zero, or that not all of the `f(x)`
are zero; `$x$ is not less than $k$ for some integer $k$` that there is such a `k`, or that there is none with `x<k`. A range in front, one after a
comma, `for any`, and the range of another statement (`$x$ is not zero and $y<k$ for some integer $k$`) are clear, and `does not exceed` is a comparison. -/
def negatedRange (toks : List PTok) : Option Codes :=
  let starts' : List Codes := [[44], [59], [58], w!"if", w!"iff", w!"then", w!"that", w!"such", w!"where", w!"whenever", w!"when", w!"unless", w!"provided",
    w!"implies", w!"imply", w!"we", w!"there", w!"since", w!"because", w!"while", w!"whereas", w!"so", w!"hence"]
  let is := items (sentenceBody toks)
  -- (`Not every integer $n$ satisfies $n\le m$ for every integer $m$.`)
  let ofSome : Bool := (List.range is.length).any fun k => [ph!"not every", ph!"not all"].any fun w => starts w (is.drop k)
  -- `no`: the statement has a `not`; `names`: it is `neither` or `none`, and the subject goes on
  let rec go : Bool → Bool → Items → Option Codes
    | _, _, [] => none
    | no, names, i :: r =>
      if i.isIn [w!"neither", w!"none"] then go true true r
      else if i.isIn [w!"not", w!"cannot", w!"never"] then go (no || !r.head?.any (·.isIn [w!"exceed", w!"for"])) names r
      else if names && !i.isIn verbWords then go no names r
      else if i.key == w!"for" && no then
        if r.head?.any (·.isIn [w!"infinitely"]) then
          some w!"`not` with `for infinitely many` after it can mean that this fails for infinitely many of them, or that it holds for finitely many alone: for the first, put the range in front (For infinitely many integers $k$, …)"
        else if ofSome && r.head?.any (·.isIn [w!"every", w!"all", w!"each"]) then
          some w!"`not every` with a range after the statement can mean that one object fails for all of the range, or that one object fails for some of it: write it with `there is` (There is an integer $n$ such that $n>m$ for some integer $m$, … for every integer $m$)"
        else if r.head?.any (·.isIn [w!"every", w!"all", w!"each"]) then
          some w!"`not` with a range after it (`is not zero for every $x$`) can mean that this fails for each $x$, or that it does not hold for all of them: put the range first (For every $x$, …), or write `for any`"
        else if r.head?.any (·.isIn [w!"some"]) then
          some w!"`not` with `for some` after it (`is not zero for some $x$`) can mean that there is one $x$ for which this fails, or that there is none for which it holds: write `there is … $x$ such that …` or `there is no … $x$ such that …`"
        else go no false r
      else go (no && !i.isIn starts' && !(i.isIn [w!"and", w!"or", w!"but"] && startsClause r)) false r
  go false false is

/-- The words of a sentence as text, where they are words alone. -/
def asText (is : Items) : Option Codes := is.foldl (fun acc i => acc.bind fun a => match i with
  | .wd w t => let w := (match t.tok with | .word v => v | _ => w)
    some (if a.isEmpty || a.getLast? == some 45 then a ++ w else a ++ [32] ++ w)
  | .ot t => if t.tok == .punct 45 then some (a ++ [45]) else none
  | .mt _ => none) (some [])

/-- Words that end a list of predicates (`is not prime and not even if …`). -/
def predicateEnds : List Codes := [[59], [58], w!"then", w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"such", w!"that", w!"which", w!"where",
  w!"whose", w!"while", w!"whereas", w!"but", w!"because", w!"since", w!"so", w!"hence", w!"thus", w!"therefore", w!"implies", w!"imply", w!"for"]

/-- Words with which no further predicate begins, but a statement or a predicate with a verb of its own. -/
def newStatement : List Codes := [w!"not", w!"neither", w!"either", w!"both", w!"nor", w!"it", w!"its", w!"their", w!"they", w!"we", w!"there", w!"every", w!"each",
  w!"all", w!"any", w!"some", w!"no", w!"none", w!"the", w!"this", w!"these", w!"one", w!"if", w!"then", w!"for", w!"hence", w!"thus", w!"therefore", w!"so",
  w!"also", w!"moreover", w!"consequently", w!"that", w!"which", w!"such", w!"let", w!"exactly", w!"with"]

/-- The finding about `is not A and B`, `is not A or B`, where nothing shows whether `not` denies the first predicate alone or both of them. A predicate with a `not` or a
verb of its own is clear (`is not A and not B`, `is not A and is B`), and so are `is not both A and B` and `is neither A nor B`. `verbs`: those of the
article. -/
def unclearNegation (verbs : List Codes) (toks : List PTok) : Option Unclear :=
  let is := items (sentenceBody toks)
  if !has [w!"not", w!"cannot", w!"never"] is || !has [w!"and", w!"or"] is then none else
  let ends (i : Item) : Bool := i.isIn ([44] :: w!"and" :: w!"or" :: predicateEnds) || (match i with | .ot t => t.tok != .punct 45 | _ => false)
  let isJoin (i : Item) : Bool := i.isIn [w!"and", w!"or"]
  let at' (k : Nat) : Option Unclear := do
    let prev ← is[k - 1]?
    if k == 0 then none
    -- the place behind the negation, the verb, and whether it stands in a relative clause (`a set that is not empty and bounded has …`)
    let copula (i : Item) : Bool := i.isIn [w!"is", w!"are", w!"be"]
    let start ← match (is[k]?).map (·.key) with
      | some w =>
        if w == w!"not" && copula prev then some (k + 1)
        else if w == w!"not" && prev.isIn [w!"and", w!"or", w!"but", [44]] then some (k + 1)
        else if w == w!"never" && copula prev then some (k + 1)
        else if w == w!"cannot" && (is[k + 1]?).any (·.key == w!"be") then some (k + 2)
        else if w == w!"not" && (is[k + 1]?).any (·.key == w!"be") then some (k + 2) else none
      | none => none
    let v ← (List.range (k + 2)).reverse.find? fun j => (is[j]?).any copula
    let plural := (is[v]?).any (·.key == w!"are")
    let relative := v ≥ 1 && (is[v - 1]?).any (·.isIn [w!"that", w!"which", w!"who"])
    let isVerb (first : Bool) (w : Codes) : Bool := verbWords.contains w || verbs.contains w || (first && !plural && w.getLast? == some 115 &&
      ![w!"ss", w!"us", w!"is"].contains (w.drop (w.length - 2)))
    if (is[start]?).any (·.isIn [w!"both", w!"either", w!"neither", w!"all", w!"every", w!"each", w!"any", w!"only", w!"necessarily", w!"exactly", w!"just", w!"always",
      w!"true", w!"possible", w!"clear"]) then none
    -- the predicate that starts at a place, if it has no verb: its words, up to the next `and`, `or` or the end of the list
    let plain (j : Nat) : Option Items := do
      let .wd w _ ← is[j]? | none
      if newStatement.contains w || isVerb true w then none
      let m := (is.drop j).takeWhile fun i => !ends i && !(relative && i.isIn verbWords)
      if !relative && m.any (·.isIn verbWords) then none
      -- (`of order $n$ and size $m$`: one more object of the predicate before)
      let ws := m.takeWhile (!·.isM)
      if ws.length < m.length && !ws.any (·.isIn [w!"than", w!"to", w!"by", w!"at", w!"on", w!"in", w!"of", w!"with", w!"from", w!"over", w!"under", w!"modulo", w!"into"]) then none
      some m
    let first := (is.drop start).takeWhile (!ends ·)
    if first.isEmpty || first.any (·.isM) && has [w!"with"] first then none
    -- (`every integer that is not prime is odd or even`: the `or` stands in the main clause)
    if relative && first.any (fun i => i.isIn verbWords || i.isIn verbs) then none
    -- (`is not the sum of a square and a cube`: `and` stands between the two parts of the sum)
    if (is[start + first.length]?).any (·.key == w!"and") && has [w!"sum", w!"product", w!"difference", w!"union", w!"intersection", w!"quotient", w!"ratio", w!"between",
      w!"maximum", w!"minimum", w!"distance", w!"mean", w!"composition"] first then none
    -- the first `and` or `or` that a plain predicate follows; a formula behind it can be one more object (`divisible by $2$ and $3$`)
    let rec scan : Nat → Nat → Option (Nat × Items)
      | 0, _ => none
      | f + 1, j => match is[j]? with
        | some i =>
          if isJoin i then
            match plain (j + 1), is[j + 1]? with
            | some m, _ => some (j, m)
            | none, some (.mt ts) => if isStatement ts || (is[j + 2]?).any (fun x => !ends x) then none else scan f (j + 2)
            | none, _ => none
          -- (`is not empty, bounded and closed`)
          else if i.key == [44] then do
            let m ← plain (j + 1)
            let j' := j + 1 + m.length
            let j' := if (is[j']?).any (·.key == [44]) then j' + 1 else j'
            if (is[j']?).any isJoin then (plain (j' + 1)).map fun m' => (j', m') else none
          else none
        | none => none
    let (j, m) ← scan 4 (start + first.length)
    let disj := (is[j]?).any (·.key == w!"or")
    -- (`closed, not empty and bounded above`: the commas make a list, whose last item stands behind `and`, and `not` is about its own item)
    let listed := ((is.take (k - 1)).drop (v + 1))
    if !disj && prev.key == [44] && !listed.isEmpty && !listed.any (fun i => isJoin i || i.isIn [w!"not", w!"neither", w!"either", w!"both", w!"nor"]) then none
    let verb : Codes := if plural then w!"are" else if (is[v]?).any (·.key == w!"be") then w!"be" else w!"is"
    let one := (asText first).getD w!"A"
    -- (`is not bounded above and below`)
    let sides : Bool := (first.getLast?).any (·.isIn [w!"above", w!"below"]) && m.length == 1 && m.all (·.isIn [w!"above", w!"below"])
    let two := (asText (if sides then first.dropLast ++ m else m)).getD w!"B"
    let (one, two) := if (asText first).isNone || (asText m).isNone then (w!"A", w!"B") else (one, two)
    -- (`not empty, closed and bounded`: the words between the first and the last one)
    let between := (asText (((is.take j).drop (start + first.length)).filter (·.key != [44]))).getD []
    -- (`Every integer that is not even and positive …`)
    let ofEvery : Bool := relative && has [w!"every", w!"each", w!"all", w!"any", w!"no"] (is.take v)
    let msg := (if between.isEmpty then w!"`not` may deny both words behind it or the first one alone: " else w!"`not` may deny all the words behind it or the first one alone: ") ++
      (if disj && plural && !relative then
        w!"write a statement for each object, with `is neither " ++ one ++ w!" nor " ++ two ++ w!"` or with `is " ++ two ++ w!" or not " ++ one ++ w!"`"
      else if disj then
        w!"write `" ++ verb ++ w!" neither " ++ one ++ (if between.isEmpty then [] else w!" nor " ++ between) ++ w!" nor " ++ two ++ w!"`, or put the word that is denied last (`" ++
          verb ++ [32] ++ (if between.isEmpty then [] else between ++ w!" or ") ++ two ++ w!" or not " ++ one ++ w!"`)"
      else if !between.isEmpty then
        w!"put the words that are not denied first (`" ++ between ++ w!", not " ++ one ++ w!" and " ++ two ++ w!"`), or write a sentence for each"
      else if ofEvery then
        w!"put the word that is not denied first (`that " ++ verb ++ [32] ++ two ++ w!" and not " ++ one ++ w!"`), or say it with `if` (If an integer $n$ is not both " ++ one ++
          w!" and " ++ two ++ w!", then …)"
      -- (`$a$ and $b$ are not both zero and coprime` says something else)
      else if plural then w!"write a verb with each of them (`" ++ verb ++ w!" not " ++ one ++ w!" and " ++ verb ++ [32] ++ two ++ w!"`, `" ++ verb ++ w!" not " ++ one ++ w!" and " ++ verb ++
        w!" not " ++ two ++ w!"`)"
      else w!"write `" ++ verb ++ w!" not both " ++ one ++ w!" and " ++ two ++ w!"`, or a verb with each of them (`" ++ verb ++ w!" not " ++ one ++ w!" and " ++ verb ++ [32] ++ two ++ w!"`)")
    let sentence (s : Items) : List PTok := flat s ++ [period (posOf is)]
    some ⟨msg, [sentence (is.take j ++ is.drop (j + 1 + m.length)), sentence (is.take (v + 1) ++ is.drop (j + 1))]⟩
  (List.range is.length).findSome? at'

/-- The finding about `is A and B or C` and `is A or B and C`, where nothing shows which of the two words joins first. `either` and `both` show it, and `or` can stand inside one
predicate (`greater than or equal to`, `bounded above or below`). -/
def mixedPredicates (toks : List PTok) : Option Unclear :=
  let is := items (sentenceBody toks)
  if !has [w!"and"] is || !has [w!"or"] is then none else
  let sentence (s : Items) : List PTok := flat s ++ [period (posOf is)]
  let sides : List Codes := [w!"above", w!"below", w!"left", w!"right", w!"addition", w!"multiplication", w!"sums", w!"products", w!"unions", w!"intersections"]
  (List.range is.length).findSome? fun k => do
    let v ← is[k]?
    if !v.isIn [w!"is", w!"are", w!"be"] then none
    let list := (is.drop (k + 1)).takeWhile fun i => !i.isIn ([44] :: verbWords ++ predicateEnds) && (match i with
      | .ot t => t.tok == .punct 45
      | .mt ts => !isStatement ts
      | _ => true)
    if has [w!"either", w!"both", w!"neither", w!"nor", w!"not", w!"never"] list then none
    -- the places of `and` and `or` that a predicate follows
    let begins (i : Item) : Bool := match i with | .wd w _ => !newStatement.contains w && !verbWords.contains w && w != w!"equal" | _ => false
    let joins := (List.range list.length).filter fun j => (list[j]?).any (·.isIn [w!"and", w!"or"]) && (list[j + 1]?).any begins &&
      !(j > 0 && (list[j - 1]?).any (·.isIn sides) && (list[j + 1]?).any (·.isIn sides))
    if !list.head?.any begins then none
    let (a, b) ← (joins.zip (joins.drop 1)).find? fun (a, b) => (list[a]?).map (·.key) != (list[b]?).map (·.key)
    let from' := ((joins.filter (· < a)).getLast?.map (· + 1)).getD 0
    let till := ((joins.find? (· > b))).getD list.length
    let text (i j : Nat) (d : Codes) : Codes := (asText ((list.take j).drop i)).getD d
    let one := text from' a w!"A"
    let two := text (a + 1) b w!"B"
    let three := text (b + 1) till w!"C"
    let verb := if v.key == w!"be" then w!"is" else v.key
    let first := (list[a]?).any (·.key == w!"and")
    let msg := w!"`and` and `or` without a comma between them can be grouped in two ways: " ++ (if first then
        w!"write `" ++ verb ++ w!" " ++ one ++ w!" and either " ++ two ++ w!" or " ++ three ++ w!"`, or repeat the subject after a comma (`$x$ " ++ verb ++ w!" " ++ one ++
          w!" and " ++ two ++ w!", or $x$ " ++ verb ++ w!" " ++ three ++ w!"`)"
      else w!"repeat the subject after a comma where the outer one joins (`$x$ " ++ verb ++ w!" " ++ one ++ w!", or $x$ " ++ verb ++ w!" " ++ two ++ w!" and " ++ three ++
        w!"`, `$x$ " ++ verb ++ w!" " ++ one ++ w!" or " ++ two ++ w!", and $x$ " ++ verb ++ w!" " ++ three ++ w!"`)")
    some ⟨msg, [sentence (is.take (k + 1 + b) ++ is.drop (k + 1 + till)), sentence (is.take (k + 1 + from') ++ is.drop (k + 1 + a + 1))]⟩

/-! ### Ranges and conditions behind an existence

`There is no prime $p$ with $n<p\le2n$ for $n\ge1$.`: the range says for which `n` this is so, and there may be another `p` for each of them. `There is a constant $C$ with
$f(x)\le C$ for $x>0$.`: one `C` for all `x`. Only what the letters are shows which of both is meant. -/

/-- An existence of a sentence. `denied`: the words say that there is no such object; `counted`: they say how many there are; `one`: the noun is a `constant`, which is one for all
values; `own`: the letters of the objects; `front`: the letters that stand before it; `body`: what its clause says of them. `behind`: it stands behind the statement that it is about,
`$f(x)=0$ for some real number $x$ such that …`; its `body` begins with the condition. -/
structure Existence where
  denied : Bool
  counted : Bool
  one : Bool
  own : List Codes
  front : List Codes
  body : Items
  behind : Bool := false

/-- What the first words of a phrase say of the number of its objects: whether there is none, whether they count them, and how many words this takes. -/
def counting (r : Items) : Bool × Bool × Nat :=
  if starts ph!"no" r then (true, false, 1)
  else if starts ph!"at most" r || starts ph!"a unique" r || starts ph!"one unique" r then (false, true, 2)
  -- (`at least two …` says that there are some, as `there is` does)
  else if starts ph!"at least" r then (false, false, 2)
  else if starts ph!"one and only one" r then (false, true, 4)
  else if r.head?.any (·.isIn [w!"exactly", w!"precisely", w!"infinitely", w!"finitely", w!"only"]) then (false, true, 1)
  else (false, false, 0)

/-- The words with which an existence begins at the front of `r`, `prev` before it: whether they deny it, whether they count, and what follows them. -/
def existenceHead (prev : Option Item) (r : Items) : Option (Bool × Bool × Items) := do
  let i ← r.head?
  let rest := r.drop 1
  if i.key == w!"there" then
    let rest := rest.dropWhile (·.isIn [w!"also", w!"always", w!"then", w!"thus", w!"hence", w!"therefore", w!"clearly", w!"still"])
    match after [ph!"is not", ph!"are not", ph!"does not exist", ph!"do not exist", ph!"cannot be", ph!"cannot exist", ph!"can not be"] rest with
    | some r' => some (true, false, r')
    | none =>
      let r' ← after [ph!"is", ph!"are", ph!"exists", ph!"exist", ph!"must be", ph!"must exist", ph!"can be"] rest
      let (d, c, n) := counting r'
      some (d, c, r'.drop n)
  -- (`No real number $x$ satisfies …`, `Not every …`, `Exactly one …`)
  else if prev.all (·.isIn [[44], [59], [58], w!"then", w!"that", w!"if", w!"and", w!"or", w!"but", w!"so", w!"hence", w!"thus", w!"therefore", w!"moreover", w!"whenever",
      w!"when", w!"unless", w!"since", w!"because", w!"because", w!"while"]) then
    if starts ph!"not every" r || starts ph!"not all" r then some (true, false, r.drop 2)
    else if i.key == w!"some" then some (false, false, rest) else
    let (d, c, n) := counting r
    if d || c then some (d, c, r.drop n) else none
  -- (`$A$ contains no element $x$ with …`)
  else if i.isIn [w!"has", w!"have", w!"contains", w!"contain", w!"admits", w!"admit"] then
    let (d, c, n) := counting rest
    if d || c then some (d, c, rest.drop n) else if rest.head?.any (·.isIn [w!"a", w!"an"]) then some (false, false, rest) else none
  else none

/-- The clause at the front of `is`: up to a semicolon, or to a comma with a word behind it that begins another statement. A condition that goes on with a letter of `own` belongs to it. -/
def clauseFront (own : List Codes) : Nat → Items → Items
  | 0, _ | _, [] => []
  | f + 1, i :: r =>
    if i.isIn [[59], [58], w!"then"] then [] else
    if i.key != [44] then i :: clauseFront own f r else
    let joined : Bool := r.head?.any (·.isIn [w!"and", w!"or", w!"but"])
    let next := (r.drop 1).takeWhile fun x => !x.isIn [[44], [59], w!"and", w!"or"]
    if (joined && !(lettersIn next).any own.contains) || r.head?.any (·.isIn [w!"so", w!"hence", w!"thus", w!"then", w!"we", w!"while", w!"whereas", w!"since", w!"because", w!"where",
        w!"which", w!"that", w!"there", w!"therefore", w!"moreover", w!"it"]) then []
    else i :: clauseFront own f r

/-- The existence that begins with the place `k` of a sentence, if its objects have letters. -/
def existenceAt (known : List Codes) (is : Items) (k : Nat) : Option Existence := do
  -- (`$f(x)=0$ for some real number $x$ such that …`, behind the statement)
  let stated := dropCommaEnd (is.take k)
  let behind : Bool := starts ph!"for some" (is.drop k) && stated.any (·.isM) && !stated.getLast?.any (·.isIn [w!"then", w!"that", w!"if", w!"and", w!"or", w!"but", w!"so", w!"hence",
    w!"thus", w!"therefore", w!"moreover", w!"whenever", w!"when", w!"unless", w!"since", w!"because", w!"while", w!"have"])
  let (denied, counted, r) ← if behind then some (false, false, is.drop (k + 2)) else existenceHead (if k == 0 then none else is[k - 1]?) (is.drop k)
  -- (`there are exactly $n$ integers $k$ with …`: the letter of the objects stands behind their noun)
  let r := match r with
    | .mt _ :: .wd w _ :: r' => if ![w!"and", w!"with", w!"such", w!"satisfying", w!"in", w!"of", w!"on", w!"for", w!"so", w!"if", w!"that", w!"which", w!"where", w!"when", w!"whenever",
        w!"or", w!"whose"].contains w && !verbWords.contains w && (r'.takeWhile (!·.isIn [[44], w!"with", w!"such", w!"satisfying", w!"that", w!"which"])).any (·.isM) then r.drop 1 else r
    | _ => r
  let (t, _) ← (phraseFormulas (say 0 ph!"no" ++ r)).head?
  let words := r.takeWhile fun x => match x with | .mt ts => (ts.head?.map (·.pos)) != (t.head?.map (·.pos)) | _ => true
  -- (`there is no real number $x$` introduces its own `x`, also where the text has one; `there is $x$` may be about the older one)
  let noun : Bool := words.any fun x => !x.isIn ([w!"a", w!"an", w!"one", w!"some", w!"another", w!"other", w!"more", w!"distinct", w!"different", w!"exactly", w!"at", w!"least",
    w!"most", w!"precisely", w!"no"] ++ numberWords.map (·.1))
  -- (no other statement between the words and the letter)
  if words.any (·.isIn ([[44], w!"such", w!"with", w!"satisfying", w!"that", w!"which", w!"where", w!"for", w!"if", w!"when", w!"whenever", w!"unless", w!"provided",
    w!"assuming", w!"once", w!"as", w!"since", w!"because"] ++ verbWords)) then none
  let rec list : Nat → List (List PTok) → Items → List (List PTok) × Items
    | 0, acc, r => (acc, r)
    | f + 1, acc, r => match r with
      | .ot c :: .mt a :: r' => if c.tok == .punct 44 then list f (acc ++ [a]) r' else (acc, r)
      | .wd w _ :: .mt a :: r' => if w == w!"and" then list f (acc ++ [a]) r' else (acc, r)
      | .ot c :: .wd w _ :: .mt a :: r' => if c.tok == .punct 44 && w == w!"and" then list f (acc ++ [a]) r' else (acc, r)
      | _ => (acc, r)
  let (ts, body) := list (r.length + 1) [t] (r.drop (words.length + 1))
  let front := lettersIn (is.take k)
  let named (t : List PTok) : List Codes := match headLetters t with
    | [] => letters (formulaOf 0 ((bodyOf t).takeWhile (!isRelTok ·.tok)))
    | ls => ls
  let own := ((ts.flatMap named).filter fun x => (noun || !known.contains x) && (behind || !front.contains x)).eraseDups
  if own.isEmpty then none
  let body := clauseFront own (body.length + 1) body
  if !behind then return { denied, counted, one := words.any (·.isIn [w!"constant", w!"constants"]), own, front, body }
  -- (only with a condition of the object. `If $a>0$, for some real number $x$ with $x>a$ we have …`: in front of its statement)
  let place : Nat := match body with | i :: .mt u :: _ => if i.isIn [w!"of", w!"in"] && !isStatement u then 2 else 0 | _ => 0
  if ![ph!"such that", ph!"with", ph!"satisfying", ph!"for which"].any (starts · (body.drop place)) || (stated.length < k && has [[44], w!"we", w!"there", w!"it"] body) then none
  some { denied, counted, one := false, own, front := front.filter (!own.contains ·), body := body.drop place, behind }

/-- The tokens up to the parenthesis that closes. -/
def untilParen : Nat → List PTok → List PTok
  | _, [] => []
  | d, t :: r =>
    if t.tok == .msym 41 then (if d == 0 then [] else t :: untilParen (d - 1) r)
    else t :: untilParen (if t.tok == .msym 40 then d + 1 else d) r

/-- The letters on which the objects `own` depend in a formula: `x` and `n` in `f(x)>a_n`, `x` in `x\in A`. -/
def argumentsOf (own : List Codes) (ts : List PTok) : List Codes :=
  let rec go : Nat → List PTok → List Codes
    | 0, _ | _, [] => []
    | f + 1, t :: r =>
      if own.contains (symKey t) then
        -- (`f'(x)`, `f^2(x)`)
        let r' : List PTok := match r with
          | e :: r' => if e.tok == Tok.msym 94 then (match r' with
              | g :: r'' => if g.tok == Tok.lbrace then ((takeGroup r').map fun (x : List PTok × List PTok) => x.2).getD r'' else r''
              | [] => []) else r
          | [] => []
        match r' with
        | p :: q =>
          if p.tok == Tok.msym 40 then letters (formulaOf 0 (untilParen 0 q)) ++ go f r
          else if p.tok == Tok.msym 95 then (match q with
            | g :: q' => if g.tok == Tok.lbrace then (match takeGroup q with | some (a, _) => letters (formulaOf 0 a) | none => []) ++ go f r else [symKey g] ++ go f q'
            | [] => [])
          else go f r
        | [] => []
      else go f r
  let b := bodyOf ts
  let inSet : List Codes := match splitTop (fun t => [Tok.cmd w!"in", .cmd w!"notin"].contains t) b with
    | some (l, _, r) => if (letters (formulaOf 0 (r.take 1))).any own.contains then letters (formulaOf 0 l) else []
    | none => []
  go (b.length + 1) b ++ inSet

/-- What is wrong with what stands behind an existence, or the place of a `for` or `whenever` that is a condition in front of it (`$a$` was introduced before `There is no real number $x$ with $x^2=a$ for
$a<0$.`), or of an `if` with the values for which one constant is meant (`There is a constant $C$ such that $f(x)\le C$ if $x>0$.`). -/
inductive BehindExistence where
  | issue (msg : Codes)
  | outside (pos : Nat)
  | all (pos : Nat)

/-- Whether a range without `every` or `all` stands here, `$n\ge1$` or `positive integers $n$` behind `for`. -/
def bareRange (r : Items) : Bool :=
  let ws := r.takeWhile fun x => match x with | .wd .. => true | _ => false
  (r[ws.length]?).any (·.isM) && ws.length ≤ 4 && !ws.any (·.isIn ([w!"every", w!"all", w!"each", w!"any", w!"some", w!"no", w!"a", w!"an", w!"the", w!"this", w!"that", w!"these", w!"those",
    w!"which", w!"infinitely", w!"finitely", w!"exactly", w!"precisely", w!"at", w!"almost", w!"sufficiently", w!"large", w!"small", w!"many", w!"most", w!"few", w!"its", w!"their", w!"both",
    w!"either", w!"instance", w!"example", w!"such", w!"with", w!"if", w!"we"] ++ numberWords.map (·.1)))

/-- The finding about `for any` behind a denied existence. -/
def anyBehindNo : Codes := w!"behind `there is no …` or `no …`, `for any $y$` can mean `for some $y$` or `for every $y$`: write one of these"

/-- The range in front of the last statement of a clause, `all integers $n\ge N$` of `such that $N>5$, and for all integers $n\ge N$ we have $a_n<1$`. -/
def rangeInFront (is : Items) : Items :=
  let rec last : Items → Items → Items
    | cur, [] => cur
    | cur, i :: r => if i.key == [59] || (i.key == [44] && r.head?.any (·.isIn [w!"and", w!"or", w!"but"])) then last r r else last cur r
  match (last is is).dropWhile (·.isIn [w!"such", w!"that", w!"and", w!"or", w!"but", [44]]) with
  | i :: r => if i.key == w!"for" then r.takeWhile (!·.isIn [[44], w!"we", w!"it"]) else []
  | [] => []

/-- The letters that the phrases of a condition introduce, with those behind `and`: `u` and `v` of `if there are integers $u$ and $v$ with $au+bv=1$`, `a` and `b` of
`if $n=ab$ for some integers $a>1$ and $b>1$`. -/
def phraseHeads (is : Items) : List Codes :=
  let first := (phraseFormulas is).map (·.1)
  let rec go : Bool → Items → List Codes
    | _, [] => []
    | on, .mt ts :: r => let on := on || first.contains ts; (if on then headLetters ts else []) ++ go on r
    | on, i :: r => go (on && (i.key == w!"and" || (i.key == [44] && (r.head?.any (·.key == w!"and") || (r[1]?).any (·.isIn [[44], w!"and"]))))) r
  (phraseLetters is ++ go false is).eraseDups

/-- Whether a formula is an estimate of a value of a function or a term of a sequence with the letters `vs` by one of the constants `own`, `|f(x)|\le C` and `|a_n|\le Cn` with
`x` and `n`: a constant for each of the values would say nothing. Another letter is such a constant where it is one side of the estimate, `\delta` of `f(x)\ge\delta`, and is none
for a counted object (`there is a prime $p$ with $p>a_n$ for $n\ge1$`). -/
def estimateBy (own vs : List Codes) (ts : List PTok) : Bool :=
  let body := bodyOf ts
  let relation (i : Nat) : Bool := (body[i]?).all (isRelTok ·.tok)
  let constant (v : Codes) : Bool := [w!"C", w!"c", w!"K", w!"M", w!"L"].contains (v.takeWhile fun c => c != 95 && c != 39) ||
    (!Math.isIndexLetter v && ![w!"p", w!"q"].contains (v.takeWhile fun c => c != 95 && c != 39) &&
      body.zipIdx.any fun (t, i) => symKey t == v && (i == 0 || relation (i - 1)) && relation (i + 1))
  let ls := letters ts
  let rels := relsOf (bodyOf ts)
  let mine := own.filter ls.contains
  !rels.isEmpty && rels.all (fun t => isLe t || isGe t || t == .msym 60 || t == .msym 62) && !mine.isEmpty && mine.all constant &&
    (vs.filter ls.contains).all (argumentsOf (ls.filter fun v => !own.contains v && !vs.contains v) ts).contains

/-- What a sentence says behind one of its existences. -/
def behindExistence (known : List Codes) (e : Existence) : Option BehindExistence :=
  let known := known ++ e.front
  let new (ls : List Codes) : List Codes := (ls.filter fun x => !known.contains x && !e.own.contains x).eraseDups
  -- (`such that for all integers $n\ge N$ we have $a_n<1$ if $a_{n-1}<1$`: the range in front of this statement introduces `n`)
  let ranged (p : Nat) : List Codes := new (lettersIn (rangeInFront (e.body.takeWhile (·.pos != p))))
  let ofOwn (ls : List Codes) : Bool := ls.any e.own.contains
  -- (behind a statement: a letter that this statement names too, `$f(x)=y$ for some real number $x$ with $x>1$ if $y>0$`, is one of the whole sentence)
  let within (runs : List Items) (ls : List Codes) : Bool := runs.any fun s => (lettersIn s).any ls.contains
  let onObject : BehindExistence := .issue w!"the condition at the end is about the object of `no` or `there is` (`no real number $x$ satisfies $x^2=4$ unless $x=2$`), and may be read inside of the existence or not: write `every real number $x$ with $x^2=4$ satisfies …`, or put the condition into the description (`no real number $x$ with $x<3$ satisfies …`)"
  let rec go : Nat → List Items → Items → Option BehindExistence
    | 0, _, _ | _, _, [] => none
    | f + 1, runs, i :: r =>
      let said : Bool := runs.any (!·.isEmpty)
      -- (functions, which are computed only where they are asked for: the rest of the sentence is looked at once, whatever words part it)
      let arguments (_ : Unit) : List Codes := runs.flatMap fun s => s.flatMap fun x => match x with | .mt ts => argumentsOf e.own ts | _ => []
      let on (_ : Unit) : Option BehindExistence := match runs with
        | s :: ss => go f ((s ++ [i]) :: ss) r
        | [] => go f [[i]] r
      -- (`such that for any $y$ we have …`: in front of its own statement it is `for every`)
      let opens (_ : Unit) : Bool := match (e.body.takeWhile (·.pos != i.pos)).reverse with
        | a :: b :: _ => a.key == w!"that" || (a.key == [44] && b.key == w!"that")
        | [a] => a.key == w!"that"
        | [] => false
      -- (`there is a real number $x$ such that $x>0$ if and only if $x<5$`: both sides are said of the object)
      if let some p := iffWords.find? (starts · (i :: r)) then
        let r := (i :: r).drop p.length
        let ls := (new (lettersIn (clauseFront e.own (r.length + 1) r))).filter (!(ranged i.pos).contains ·)
        if said && !ls.isEmpty && ls.all (arguments ()).contains then
          some (.issue (w!"nothing says that the equivalence holds for every value of the letter that stands for the arguments of the function that exists (`there is a function $f$ such that $f(x)=0$ " ++
            w!"if and only if $x<0$`): write `for every $x$` in front of the equivalence"))
        else go f ([] :: runs) r
      else if i.key == w!"for" && r.head?.any (·.isIn [w!"any"]) && e.denied && !opens () then
        some (.issue anyBehindNo)
      else if (i.key == w!"for" && bareRange r) || i.key == w!"whenever" then
        -- (its formulas: the first one, and those that go on with it)
        let rec list : Nat → Items → List (List PTok)
          | 0, _ => []
          | g + 1, r => match r with
            | .mt t :: r' => t :: (match r' with
              | .ot c :: .mt u :: q => if c.tok == .punct 44 && ((introOf u).isSome || (listed u).isSome) then list g (.mt u :: q) else []
              | .wd w _ :: .mt u :: q => if w == w!"and" && ((introOf u).isSome || (listed u).isSome) then list g (.mt u :: q) else []
              | _ => [])
            | _ => []
        let ts := list (r.length + 1) (r.dropWhile (!·.isM))
        let ls := (ts.flatMap letters).eraseDups
        let heads := new (ts.flatMap headLetters)
        let new' := if heads.isEmpty then new ls else heads
        if !said || ls.isEmpty then on ()
        else if ofOwn ls then (if (new ls).isEmpty && !e.behind then some onObject else on ())
        else if (new ls).isEmpty then (if !e.behind then some (.outside i.pos) else on ())
        else if e.one || (new'.all (arguments ()).contains && !(e.behind && i.key != w!"for")) then on ()
        -- (`there is $C>0$ with $|f(x)|\le C$ for $|x|\le1$`: one constant, as behind `there is a constant $C>0$`)
        else if !e.behind && !e.denied && !e.counted && (runs.flatMap fun s => s.filterMap fun x => match x with
            | .mt ts => if ofOwn (letters ts) && (letters ts).any new'.contains then some ts else none
            | _ => none).all (estimateBy e.own new') then on ()
        else if i.key == w!"whenever" && (new ls).all (ranged i.pos).contains then on ()
        else if e.behind then
          if !within runs new' then on () else
          some (.issue w!"a range behind the condition of `for some …` (`$f(x)=0$ for some real number $x$ with $x^2=a$ for $a>0$`) can mean one object for all values, or an object for each of them: put the range first (For $a>0$ we have …), or write `for every $a>0$` for one object")
        else if e.denied || e.counted || runs.any (fun s => ofOwn (lettersIn s) && (lettersIn s).any new'.contains) then
          some (.issue w!"a range behind `there is` or `no` (`there is a real number $x$ with $x^2=a$ for $a>0$`) can mean one object for all values, or an object for each of them: put the range first (For $a>0$, there is …), or write `for every $a>0$` for one object")
        else on ()
      else if (i.isIn [w!"if", w!"when", w!"unless", w!"provided", w!"assuming", w!"once"] || starts ph!"as long as" (i :: r) || starts ph!"so long as" (i :: r)) && said then
        let c := clauseFront e.own (r.length + 1) r
        -- (`if there are integers $x$ and $y$ with $ax+by=1$` introduces them)
        let mine := phraseHeads c
        let ls := (lettersIn c).filter (!mine.contains ·)
        let new' := new ls
        let head : List Codes := match c.find? (·.isM) with | some (.mt t) => letters (formulaOf 0 ((bodyOf t).takeWhile (!isRelTok ·.tok))) | _ => []
        if ofOwn ls then (if (new'.isEmpty || (e.denied && ofOwn head)) && !e.behind then some onObject else on ()) else
        let new' := new'.filter (!(ranged i.pos).contains ·)
        if !new'.isEmpty && new'.all (arguments ()).contains then
          some (.issue w!"the letter of the condition at the end stands for the arguments of the function that exists (`there is a function $f$ such that $f(x)=0$ if $x<0$`): write `for every $x<0$`")
        else
          -- (`such that $x>0$ and if $y>x$, then …`, `only if $a\ge0$`: a statement of its own, or another link)
          let before := (e.body.takeWhile (·.pos != i.pos)).getLast?
          let apart : Bool := before.any (·.isIn [w!"and", w!"or", w!"but", w!"that", w!"so", w!"hence", w!"thus", w!"therefore", w!"then", w!"only", w!"even", w!"just", [59], [58]]) ||
            (dropComma (r.drop c.length)).head?.any (·.key == w!"then")
          if apart || new'.isEmpty then on ()
          else if e.behind then
            if !within runs new' then on () else
            some (.issue w!"a condition behind `for some …` on a letter that nothing introduces (`$f(x)=0$ for some real number $x$ with $x^2=a$ if $a>0$`) can mean one object for all values, or an object for each of them: put the condition first (If $a>0$, then …), or write `for every $a>0$` for one object")
          -- (behind a comma, and with the other words, one constant is read for all values)
          else if e.one && i.key != w!"unless" then (if i.key == w!"if" && !before.any (·.key == [44]) then some (.all i.pos) else on ())
          else some (.issue w!"a condition behind `there is` or `no` on a letter that nothing introduces (`there is a real number $x$ with $x^2=a$ if $a>0$`) can mean one object for all values, or an object for each of them: put the condition first (If $a>0$, then there is …), or write `for every $a>0$` for one object")
      else if i.isIn [[44], w!"and", w!"or", w!"but", w!"such", w!"with", w!"satisfying", w!"that", w!"which", w!"whose", w!"where"] then go f ([] :: runs) r
      else on ()
  go (e.body.length + 1) [] e.body

/-- Whether a statement with `no NOUN` or `not every NOUN` as its subject begins with the place `k` of a sentence and goes on with `for any` behind its verb. The noun may have
no letter: `No integer is equal to $m^2$ for any integer $m$.` -/
def noSubjectForAny (is : Items) (k : Nat) : Bool :=
  if !([ph!"no", ph!"not every", ph!"not all"].any (starts · (is.drop k))) then false else
  match existenceHead (if k == 0 then none else is[k - 1]?) (is.drop k) with
  | some (true, _, r) =>
    let c := clauseFront [] (r.length + 1) r
    (List.range c.length).any fun i => starts ph!"for any" (c.drop i) && has verbWords (c.take i) && !(c.take i).getLast?.any (·.isIn [[44], w!"that"])
  | _ => false

/-- What a sentence says behind the first of its existences where something is to be said of it. -/
def rangeBehindExistence (known : List Codes) (toks : List PTok) : Option BehindExistence :=
  let is := items (sentenceBody toks)
  let places := List.range is.length
  (places.findSome? fun k => (existenceAt known is k).bind (behindExistence known)).orElse fun _ =>
    if places.any (noSubjectForAny is) then some (.issue anyBehindNo) else none

/-- `There is no real number $x$ with $x^2=a$ for $a<0$.` about a number `a` that was introduced before: `… if $a<0$`, the condition stands outside of the existence, also
with `whenever`.
`There is a constant $C$ such that $f(x)\le C$ if $x>0$.`: `… whenever $x>0$`, one constant for all values. -/
def conditionOutside (known : List Codes) (toks : List PTok) (ownNames : List PTok → List PTok := id) : List PTok :=
  let rec go : Nat → List PTok → List PTok
    | 0, ts => ts
    | f + 1, ts => match rangeBehindExistence known (ownNames ts) with
      | some (.outside p) => go f (ts.map fun t => if t.pos == p && !t.math && [Tok.word w!"for", .word w!"whenever"].contains t.tok then { t with tok := .word w!"if" } else t)
      | some (.all p) => go f (ts.map fun t => if t.pos == p && !t.math && t.tok == .word w!"if" then { t with tok := .word w!"whenever" } else t)
      | _ => ts
  go 4 toks

/-- The finding about a range or a condition behind an existence. -/
def existenceIssue (known : List Codes) (toks : List PTok) : Option Codes := match rangeBehindExistence known toks with
  | some (.issue msg) => some msg
  | _ => none

/-- `One can find a real number $C$ such that $f(x)\le C$ for all $x>0$.`: there is one. `states`: in the statement of a result and in a definition, where `we can find …`,
`we may choose …` and `we obtain …` say this too. In a proof they choose an object, whose letter the next sentences use, and so does `Suppose that we can find …`. `proof`: the
sentence stands in a proof, with the letters that are known there. `Choose a real number $m$ with $a<m<b$.` and `We can choose a real number $m$ with $a<m<b$.` claim that there is such
a number, and the letter holds in this sentence alone. Not without a condition directly behind the letter, nor of `any` number, nor with a letter that is known: the sentences after it
would speak of the older one. (The grammar reads `We can choose a real number $m$ such that …` as `Let $m$ be …`: that stays as it is.) -/
def foundThere (states : Bool) (proof : Option (List Codes)) (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  let words : List (List Codes) := [ph!"one can find", ph!"one can always find", ph!"we can always find", ph!"it is possible to find", ph!"it is always possible to find"] ++
    if states then [ph!"we can find", ph!"we may find", ph!"we can choose", ph!"we may choose", ph!"we can always choose", ph!"one may find", ph!"one can choose", ph!"one may choose",
      ph!"one can always choose", ph!"it is possible to choose", ph!"we obtain", ph!"one obtains"] else []
  let chosen : List (List Codes) := if proof.isSome then [ph!"we can choose", ph!"we can find", ph!"we may choose", ph!"we may find", ph!"one can choose"] else []
  if !has [w!"find", w!"choose", w!"pick", w!"obtain", w!"obtains"] is || has [w!"suppose", w!"assume", w!"let"] (is.take 4) then toks else
  let stops : List Codes := [[44], w!"the", w!"such", w!"that", w!"with", w!"for", w!"in", w!"of", w!"so", w!"if", w!"by", w!"from"] ++ verbWords
  -- (`a real number $m$ with …`. Behind `there is`, `A if and only if B` says that the existence is equivalent to `B`, and a choice cannot say this)
  let object (such : Bool) (r : Items) : Bool :=
    let ws := r.takeWhile (!·.isM)
    let more := r.drop (ws.length + 1)
    ws.length ≥ 2 && ws.length ≤ 6 && ws.head?.any (·.isIn [w!"a", w!"an"]) && !has stops ws &&
      (r[ws.length]?).any (fun i => match i with | .mt x => !(introduces { avoid := proof.getD [] } x).isEmpty | _ => false) &&
      more.head?.any (·.isIn [w!"with", w!"satisfying", w!"that", w!"such"]) && (such || !has [w!"such"] more) &&
      !(List.range more.length).any fun k => iffWords.any (starts · (more.drop k))
  let rec go : Nat → Items → Items
    | 0, r => r
    | _ + 1, [] => []
    | f + 1, i :: r => match (after words (i :: r)).orElse fun _ => (after chosen (i :: r)).filter (object false) with
      | some r' =>
        -- (the words for the object, its letter, and what is said of it)
        let ws := r'.takeWhile (!·.isM)
        let more := r'.drop (ws.length + 1)
        if ws.length > 6 || has stops ws || !(r'[ws.length]?).any (·.isM) || !has ([w!"such", w!"with", w!"satisfying", w!"which", w!"so"] ++ if proof.isSome then [w!"that"] else []) more then i :: go f r else
        let many : Bool := !ws.head?.any (·.isIn [w!"a", w!"an", w!"one", w!"at"]) && ws.getLast?.any fun x => x.key.getLast? == some 115
        say i.pos [w!"there", if many then w!"are" else w!"is"] ++ go f r'
      | none => i :: go f r
  -- (`Now choose a real number $m$ such that $a<m<b$.`)
  let lead := is.takeWhile (·.isIn [w!"now", w!"next", w!"then", w!"so", w!"hence", w!"thus", w!"therefore", [44]])
  let out := match (if proof.isSome then (after [ph!"choose", ph!"pick"] (is.drop lead.length)).filter (object true) else none) with
    | some r => lead ++ say (posOf (is.drop lead.length)) ph!"there is" ++ r
    | none => go (is.length + 1) is
  if out == is then toks else flat out ++ toks.drop body.length

/-- `$A$ has an element $x$ with $x\le y$ for all $y\in A$.`: `… such that $x\le y$ for all $y\in A$`, one `x` for all `y`, as behind `there is`. (Behind `with`, the forms take the
range for one of the whole statement.) `$A$ contains an element $x$ with …`, `$A$ has no element $x$ with …`: `there is an element $x$ of $A$ with …`, where the subject is a formula. -/
def hasAsThere (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  let own : List Codes := [w!"has", w!"have"]
  let verbs : List Codes := own ++ [w!"contains", w!"contain", w!"admits", w!"admit"]
  if !has verbs is then toks else
  let openers : List Codes := [[44], [59], [58], w!"then", w!"that", w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"and", w!"or", w!"but", w!"so", w!"hence", w!"thus",
    w!"therefore", w!"moreover", w!"since", w!"because", w!"while"]
  let stops : List Codes := [[44], w!"the", w!"such", w!"that", w!"with", w!"satisfying", w!"which", w!"whose", w!"for", w!"if"] ++ verbWords
  let at' (k : Nat) : Option Items := do
    let v ← is[k]?
    if !v.isIn verbs then none
    let r := is.drop (k + 1)
    let (denied, counted, _) := counting r
    let ws := r.takeWhile (!·.isM)
    if ws.length > 7 || has stops ws || !(denied || counted || ws.head?.any (·.isIn [w!"a", w!"an", w!"some"])) then none
    let t ← r[ws.length]?
    let behind := r.drop (ws.length + 1)
    -- (`an element $x$ of $B$ with …`)
    let of' := if behind.head?.any (·.isIn [w!"of", w!"in"]) && (behind[1]?).any (·.isM) then behind.take 2 else []
    let behind := behind.drop of'.length
    let short : Bool := behind.head?.any (·.isIn [w!"with", w!"satisfying"])
    if !(short || starts ph!"such that" behind || starts ph!"for which" behind) then none
    let link := if short then 1 else 2
    -- (the condition, with the words that a display has)
    let c := items (displaysInLine (flat (clauseFront (lettersIn [t]) (behind.length + 1) (behind.drop link))))
    if !(List.range c.length).any fun j => (c[j]?).any (·.key == w!"for") && (c[j + 1]?).any (·.isIn [w!"all", w!"every", w!"each", w!"any"]) then none
    let such : Option Items := if short then some (is.take (k + 1) ++ ws ++ [t] ++ of' ++ say (posOf behind) ph!"such that" ++ behind.drop 1) else none
    if v.isIn own && !(denied || (counted && !starts ph!"a unique" r)) then such else
    -- the subject
    let front := is.take (k - 1)
    let noun := front.reverse.takeWhile fun x => match x with | .wd w _ => !openers.contains w && w != w!"the" | _ => false
    let front := if (front.reverse.drop noun.length).head?.any (·.key == w!"the") then front.take (front.length - noun.length - 1) else front
    let subject := if k == 0 then none else is[k - 1]?
    let plain : Bool := match subject with | some (.mt s) => !isStatement s | _ => false
    if !plain || !of'.isEmpty || !front.getLast?.all (·.isIn openers) then such else
    let s ← subject
    let many : Bool := !ws.head?.any (·.isIn [w!"a", w!"an", w!"one", w!"at", w!"some"]) && ws.getLast?.any fun x => x.key.getLast? == some 115
    let inside : Bool := v.isIn own || ws.getLast?.any (·.isIn [w!"element", w!"elements", w!"point", w!"points", w!"member", w!"members", w!"zero", w!"zeros", w!"root", w!"roots"])
    some (front ++ say v.pos [w!"there", if many then w!"are" else w!"is"] ++ (if ws.head?.any (·.key == w!"some") then say v.pos ph!"a" ++ ws.drop 1 else ws) ++ [t] ++
      say v.pos [if inside then w!"of" else w!"in"] ++ [s] ++ behind)
  match (List.range is.length).findSome? at' with
  | some out => flat out ++ toks.drop body.length
  | none => toks

/-- The finding about a set whose condition names none of its objects, `the set of positive integers $k$ with $n^2>10$`. Not where the condition has a letter that nothing has
introduced (`matrices $M$ with $m_{ij}\ge0$`) or a word for the objects (`it`), nor where the formula belongs to a noun (`graphs $G$ with $n\ge3$ vertices`). -/
def idleSet (known : List Codes) (toks : List PTok) : Option Codes :=
  let is := items (sentenceBody toks)
  (List.range is.length).findSome? fun i => do
    let r ← after [ph!"set", ph!"class", ph!"family", ph!"collection"] (is.drop i)
    let name := r.takeWhile (·.isM)
    let r ← after [ph!"of"] (r.drop name.length)
    let ends : List Codes := [[44], [59], w!"and", w!"or"] ++ verbWords
    let j ← r.findIdx? fun x => x.isIn ([w!"with", w!"such", w!"satisfying", w!"for", w!"that"] ++ ends)
    let cond ← after [ph!"with", ph!"such that", ph!"satisfying", ph!"for which", ph!"that satisfy"] (r.drop j)
    let cond := cond.takeWhile fun x => !x.isIn [w!"let", w!"suppose", w!"assume", w!"then"]
    let new (q : Items) : List Codes := (lettersIn q).filter (!known.contains ·)
    let k ← (new (r.take j)).head?
    let formula : Bool := match cond with
      | .mt ts :: x => isStatement ts && (x.isEmpty || x.head?.any (·.isIn ([w!"for", w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"where"] ++ ends)))
      | _ => false
    let clause : Bool := (r[j]?).any (·.isIn [w!"such", w!"for"]) && startsClause cond
    if !(formula || clause) || (lettersIn cond).any (new (name ++ r.take j)).contains || !(outerLetters cond).all known.contains ||
      has [w!"it", w!"its", w!"they", w!"their", w!"them", w!"these", w!"those", w!"whose", w!"which"] cond then none
    some (w!"the condition says nothing of the objects $" ++ k ++ w!"$ of this set: write a condition on them (the set of positive integers $k$ with $k>n$), or give it a sentence of its own (Suppose that $n>4$.)")

/-- Whether an assumption bounds a function for all objects of one range by a real number that its where-clause introduces: `Suppose that $|f(x)-f(y)|\le L|x-y|$ for all real numbers
$x$ and $y$, where $L>0$ is a real number.` It is one number for all of them, as `where $L$ is a constant` says: with a number for each of them the inequality would say nothing. Not below
two ranges, `for every $\varepsilon>0$ … for all $x$ with $|x|\le\varepsilon$`, where the number may depend on the first one, not in an equation, `$x=k^2$ for every $x\in A$`, and not an
integer. `ks`: the letters of the where-clause, `main`: the sentence without it. -/
def isBoundForAll (toks : List PTok) (ks : List Codes) (main : Items) : Bool :=
  let words : List Codes := match Grammar.whereBinder toks with
    | some (letP, _) => letP.filterMap Grammar.textWord
    | none => []
  let real : Bool := words.contains w!"real" && words.all [w!"let", w!"be", w!"a", w!"an", w!"some", w!"fixed", w!"real", w!"number", w!"numbers", w!"positive", w!"negative", w!"nonnegative",
    w!"non", w!"nonzero", w!"finite", w!"and"].contains
  let sign (t : Tok) : Bool := isLe t || isGe t || t == .msym 60 || t == .msym 62
  let bound (x : Item) : Bool := match x with
    | .mt ts => !(letters ts).any ks.contains || ((bodyOf ts).any (sign ·.tok) && (bodyOf ts).all fun t => !isRelTok t.tok || sign t.tok)
    | _ => true
  let ranges : Nat := ((List.range main.length).filter fun k => (main[k]?).any fun x => x.isIn [w!"for", w!"whenever", w!"if", w!"when"] ||
    (x.isIn [w!"every", w!"each", w!"all", w!"any"] && !(k > 0 && (main[k - 1]?).any (·.isIn [w!"for", w!"and"])))).length
  real && ranges == 1 && main.all bound && main.head?.any (·.isIn [w!"let", w!"suppose", w!"assume"]) &&
    !has [w!"some", w!"exists", w!"exist", w!"there", w!"infinitely", w!"finitely", w!"no", w!"not"] main

/-- Whether the statement takes the letter `k` as a function or a sequence at every place, `f(x)`, `f'(x)`, `a_n`, and each of the letters `vs` that its phrases introduce stands at such a
place: `$f(x)^2\ge0$ for all $x$, where $f$ is a function` is about one function for all `x`. In `$p(x)=(x-1)q(x)$ for all $x$, where $q$ is a polynomial` below `every polynomial $p$` the
`q` may be another one for each `p`. -/
def usedAsMap (vs : List Codes) (is : Items) (k : Codes) : Bool :=
  let places : List (List PTok) := is.flatMap fun x => match x with
    | .mt ts => let b := bodyOf ts
      (List.range b.length).filterMap fun i => if !(b[i]?).any (fun t => symKey t == k) then none else some (match (b.drop (i + 1)).dropWhile (·.tok == .msym 39) with
        | t :: r => if t.tok == .msym 40 then untilParen 0 r else if t.tok == .msym 95 then ((takeGroup r).map (·.1)).getD [] else []
        | [] => [])
    | _ => []
  !places.isEmpty && places.all (!·.isEmpty) && (places.any fun r => !(letters r).isEmpty) && vs.all fun v => places.any fun r => (letters r).contains v

/-- The finding for a letter that a phrase introduces and says what it is, and a where-clause at the end again: `for all integers $m$ and $n$ with $m<n$ we have $m+1\le n$, where $n$ is an
integer`. -/
def saidTwice (k : Codes) : Codes :=
  let q := w!"$" ++ k ++ w!"$"
  w!"two phrases introduce " ++ q ++ w!", one of them behind `where`: say once what " ++ q ++ w!" is, in the phrase or behind `where`"

/-- Whether the where-clause stands directly behind the words of a range that introduce the letter: `for all integers $m$ and $n$, where $n$ is a positive integer, we have …` and `… for all
$x$ and $y$ in $A$, where …` say more of it. -/
def whereAtRange (toks : List PTok) (k : Codes) : Bool := match cutLast [ph!"where"] (items (sentenceBody toks)) with
  | some (main, _, _) => let main := dropCommaEnd main; (List.range main.length).any fun j => (main[j]?).any (·.isIn [w!"for", w!"every", w!"each", w!"all", w!"any"]) &&
      !(main.drop j).any (·.isIn ([44] :: w!"with" :: w!"such" :: w!"satisfying" :: verbWords)) && (phraseNames (main.drop j)).contains (k, true)
  | none => false

/-- The finding `saidTwice` where the clause says what several letters are, or one that a list introduces: `where $m$ and $n$ are integers`. (`Grammar.whereBinder` reads the clause of new
letters only.) -/
def whereTwice (toks : List PTok) : Option Codes := do
  let (main, _, w) ← cutLast [ph!", where"] (items (sentenceBody toks))
  let subject := w.takeWhile fun x => !x.isIn [w!"is", w!"are"]
  let said := w.drop subject.length
  -- (a noun, and no condition alone: `where $n$ is odd`)
  let noun : Bool := match said with
    | v :: a :: r => if v.key == w!"is" then a.isIn [w!"a", w!"an"] else (a :: r).any fun x => match x with | .wd w _ => w.getLast? == some 115 | _ => false
    | _ => false
  -- (`Let $A,B\subseteq\mathbb{R}$, where $A$ is a subset of $B$.` says more of the `A`)
  if !noun || main.head?.any (·.isIn [w!"let", w!"fix"]) || subject.any (fun x => !(x.isM || x.isIn [w!"and", [44]])) then none
  let ks := subject.flatMap fun x => match x with | .mt ts => (singles ts).getD [] | _ => []
  let k ← ks.find? fun k => (phraseNames main).contains (k, true) && !whereAtRange toks k
  some (saidTwice k)

/-- The relations of a formula, one by one, each with its two sides: `a<c` and `c<b` of `$a<c<b$`. -/
def relationsIn (ts : List PTok) : List (List PTok × Tok × List PTok) :=
  let sides := sidesOf ts
  ((sides.zip (sides.drop 1)).zip (relsOf ts)).map fun ((l, r), t) => (l, t, r)

/-- The tokens of a formula that stand in an index or in the argument of a letter: `n+k` of `a_{n+k}`, `x+h` of `f(x+h)`. -/
def placesOf : Nat → List PTok → List PTok
  | 0, _ | _, [] => []
  | f + 1, t :: r =>
    if t.tok == .msym 95 then match takeGroup r with | some (g, r) => g ++ placesOf f r | none => []
    else match r with
      | p :: r' => if p.tok == .msym 40 && !(symKey t).isEmpty then untilParen 0 r' ++ placesOf f (r'.drop (untilParen 0 r').length) else placesOf f (p :: r')
      | [] => []

/-- What a part of a sentence states with formulas, one by one: the relations of its formulas, and what the words `divides`, `is divisible by` and `is a multiple of` say of two or three
terms, `$d$ divides $a$ and $b$`. -/
def factsOf : Nat → Items → List (List PTok × Tok × List PTok)
  | 0, _ | _, [] => []
  | f + 1, i :: r => match i with
    | .mt x =>
      let terms (r : Items) : List (List PTok) := match r with
        | .mt y :: a :: .mt z :: _ => if a.key == w!"and" && !isStatement z then [bodyOf y, bodyOf z] else [bodyOf y]
        | .mt y :: _ => [bodyOf y]
        | _ => []
      (if isStatement x then relationsIn x else match after [ph!"divides"] r with
        | some q => (terms q).map fun y => (bodyOf x, .cmd w!"mid", y)
        | none => match after [ph!"is divisible by", ph!"is a multiple of"] r with
          | some q => (terms q).map fun y => (y, .cmd w!"mid", bodyOf x)
          | none => []) ++ factsOf f r
    | _ => factsOf f r

/-- The summands of a term, `ma` and `nb` of `ma+nb`. -/
def summandsOf (ts : List PTok) : List (List PTok) :=
  let (cur, all) := (withTop 0 ts).foldl (fun (cur, all) (t, top) =>
    if top && (t.tok == .msym 43 || t.tok == .msym 45) then ([], cur :: all) else (t :: cur, all)) (([], []) : List PTok × List (List PTok))
  ((cur :: all).filter (!·.isEmpty)).map List.reverse

/-- The condition and the claim of a sentence `If $A$, then $B$`. -/
def ifParts (main : Items) : Option (Items × Items) := do
  let r ← after [ph!"if"] ((after [ph!"then", ph!"hence", ph!"moreover", ph!"in particular"] main).getD main)
  let (p, _, q) ← cut [ph!", then", ph!"then", ph!","] r
  some (p, q)

/-- Whether a sentence about the letters `ks` of a where-clause, below words that bind the letters `vs`, is one about every value of them. It is where they stand on both sides of a
relation, `$(1+x)^n\ge1+nx$ for all $x\ge-1$, where $n$ is a positive integer`, `$\log(x^p)=p\log x$`, `$a^k\equiv b^k\pmod n$`: the other side does not say which value they have, as that
of `$x=2k$` does. (An equation names a bound letter on both sides, too, or another letter.) So it is where they are the modulus and stand in one side, `$a^p\equiv a\pmod p$`, with an
inequality where they stand in the place of a term that the other side has at another place, `$a_n\le a_{n+k}$`, and beside `0` or `1` where they are exponents, `$x^n\ge1$`, or stand there
more than once, `$x^2+cx+c^2\ge0$`. And so it is with a divisor or a set of which the condition says the same for a letter of each summand: `If $d\mid a$ and $d\mid b$, then $d\mid ma+nb$`,
`If $x\in H$, then $x^n\in H$`. `$\lvert f(x)\rvert\le C\lvert x\rvert$`, `$\log x\le Cx$` and `$nx>y$` may say that there is such a number. `known`: the letters in force. -/
def holdsForEach (known vs ks : List Codes) (main : Items) : Bool :=
  let names (side : List PTok) (ls : List Codes) : Bool := (letters (formulaOf 0 side)).any ls.contains
  let count (side : List PTok) (ls : List Codes) : Nat := (side.filter fun t => ls.contains (symKey t)).length
  let rest (side : List PTok) : List Codes := (letters (formulaOf 0 side)).filter (!ks.contains ·)
  let unit (side : List PTok) : Bool := match side.filter (·.tok != .msym 45) with | [t] => t.tok == .mnum 0 || t.tok == .mnum 1 | _ => false
  let divides : Tok := .cmd w!"mid"
  let facts := factsOf (main.length + 1) main
  let mine := facts.filter fun (l, _, r) => names l ks || names r ks
  let said := match ifParts main with | some (p, _) => factsOf (p.length + 1) p | none => []
  -- (a term in words, `$a^n-b^n$ is divisible by $a-b$`, is one of a fact)
  let stated : Bool := main.all fun x => match x with
    | .mt ts => !(letters ts).any ks.contains || isStatement ts || mine.any fun (l, _, r) => l == bodyOf ts || r == bodyOf ts
    | _ => true
  let follows (l : List PTok) (t : Tok) (r : List PTok) : Bool :=
    let parts (l r : List PTok) : List PTok × List PTok := if t == divides then (l, r) else (r, l)
    let (whole, object) := parts l r
    (t == divides || t == .cmd w!"in") && !names whole ks && (summandsOf object).all fun s => said.any fun (l', t', r') =>
      let (w, o) := parts l' r'
      t' == t && w.map (·.tok) == whole.map (·.tok) && ((singles (formulaOf 0 o)).getD []).any (letters (formulaOf 0 s)).contains
  stated && !mine.isEmpty && mine.all fun (l, t, r) =>
    let modular (t : PTok) : Bool := [Tok.cmd w!"pmod", .cmd w!"bmod", .cmd w!"mod"].contains t.tok
    let m := r.dropWhile (!modular ·)
    let r := r.takeWhile (!modular ·)
    let more := (rest l ++ rest r).eraseDups
    let bound := more.filter fun v => vs.contains v || !known.contains v
    let both : Bool := let ls := if bound.isEmpty then more else bound; names l ls && names r ls
    if names l ks && names r ks then orderSign t || both || (t == divides && !(rest r).isEmpty) else
    if names m ks then (names l ks || names r ks) && both else
    let (own, other) := if names l ks then (l, r) else (r, l)
    follows l t r ||
    let free : Bool := (rest own).all (fun v => vs.contains v || !known.contains v) && (count (exponentsOf (own.length + 1) own) ks == count own ks || ks.all fun k => count own [k] != 1)
    let moved : Bool := !(rest other).isEmpty && (rest own).all (rest other).contains && (rest other).all (rest own).contains && count (placesOf (own.length + 1) own) ks == count own ks
    orderSign t && names own vs && count own ks != 0 && ((unit other && free) || moved)

/-- The words of a where-clause that says no more of its letters than that they are real numbers, with a sign or a condition on them. -/
def sayReal (words : List Codes) : Bool :=
  words.contains w!"real" && words.all [w!"let", w!"be", w!"a", w!"an", w!"some", w!"fixed", w!"given", w!"real", w!"number", w!"numbers", w!"positive", w!"negative", w!"nonnegative",
    w!"non", w!"nonzero", w!"and", w!"with", w!"such", w!"that", w!"satisfying"].contains

/-- Whether a condition says with the letters `ks` of the where-clause what holds for all objects of the one range at its end, `$f(x)=cx$ for all $x$`, `$a_{n+1}=ca_n$ for all $n$`, `$x^n=1$
for all $x\in G$`, and each side of a relation that names one of them names all letters of the range: a value for each object would say nothing, and it is one value for all of them. So it is
with any real number alone, `$f(x)=c$ for all $x$` (`real`). In `$x=2k$ for every $x\in A$`, `$f(x)=2k$ for all $x$` and `$x=ky$ for all $x,y\in A$` there may be another one for each. -/
def sameForAll (real : Bool) (ks : List Codes) (cond : Items) : Bool :=
  match (List.range cond.length).reverse.find? fun j => (cond[j]?).any (·.key == w!"for") with
  | none => false
  | some j =>
    let range := cond.drop j
    let stated := cond.take j
    let vs := match phraseLetters range, range[1]? with
      | [], some (.mt ts) => namedOf ts
      | ls, _ => ls
    let binds : List Codes := [w!"for", w!"whenever", w!"if", w!"iff", w!"when", w!"unless", w!"every", w!"each", w!"all", w!"any", w!"some", w!"exists", w!"exist", w!"there",
      w!"infinitely", w!"finitely", w!"no", w!"not", w!"or"]
    let alone (s : List PTok) : Bool := (singles (formulaOf 0 s)).any fun ls => ls.length == 1 && ls.all ks.contains
    !vs.isEmpty && !has binds stated && !has binds (range.drop 2) && !(lettersIn range).any ks.contains &&
      (lettersIn stated).any ks.contains && stated.all fun x => match x with
        | .mt ts => !(letters ts).any ks.contains || (isStatement ts && (relationsIn ts).all fun (l, _, r) => [l, r].all fun s =>
            let ls := letters (formulaOf 0 s)
            !ls.any ks.contains || vs.all ls.contains || (real && alone s))
        | _ => true

/-- Whether the where-clause is about a number of a condition that is one for all objects of the range in it (`sameForAll`): of an assumption, `Let $f$ be a function with $f(x)=cx$ for all $x$`,
of the condition of a claim, `If $f(x)=cx$ for all $x$, then …`, or of the objects of a claim, `Every function $f$ with $f(x)=cx$ for all $x$ is continuous`. -/
def isOneForAll (real : Bool) (ks : List Codes) (main : Items) : Bool :=
  let claim := (after [ph!"then", ph!"hence", ph!"moreover", ph!"in particular"] main).getD main
  let claim := dropComma claim
  let named (is : Items) : Bool := (lettersIn is).any ks.contains
  if main.head?.any (·.isIn [w!"let", w!"suppose", w!"assume"]) then sameForAll real ks main else match claim with
    | i :: r =>
      if i.key == w!"if" then (cut [ph!", then", ph!"then", ph!","] r).any fun (cond, _, _) => sameForAll real ks cond
      else if i.isIn [w!"every", w!"each", w!"any"] then (cut [ph!"with", ph!"such that", ph!"satisfying"] r).any fun (np, _, c) =>
        let j := (c.findIdx? (·.key == w!"for")).getD c.length
        let range := (c.drop j).takeWhile fun x => !x.isIn ([44] :: verbWords)
        !named np && !np.any (·.isIn ([44] :: verbWords)) && !(c.take j).any (·.isIn ([44] :: verbWords)) && sameForAll real ks (c.take j ++ range)
      else false
    | [] => false

/-- `If $f$ is continuous, then $cf$ is continuous, where $c$ is a real number.`: the claim says of a term with the letters `ks` what the condition says of a letter of this term. -/
def keepsProperty (ks : List Codes) (main : Items) : Bool := ((do
  let (p, q) ← ifParts main
  -- (`$a$ and $b$ are even`: the objects, and what is said of them, the same in the plural)
  let rec objects : Nat → Items → List (List PTok) × Items
    | 0, r => ([], r)
    | _, [] => ([], [])
    | f + 1, r@(i :: rest) => match i with
      | .mt a => match rest with
        | x :: rest' => if (x.key == w!"and" || x.key == [44]) && rest'.head?.any (·.isM) then let (os, r) := objects f rest'; (a :: os, r) else ([a], rest)
        | [] => ([a], [])
      | _ => ([], r)
  let said (ws : Items) : List Codes := (ws.filter (!·.isIn [w!"a", w!"an", w!"both"])).map fun w =>
    if w.key == w!"are" then w!"is" else if w.key.length > 3 && w.key.getLast? == some 115 then w.key.dropLast else w.key
  let (as, ws) := objects (p.length + 1) p
  let (bs, us) := objects (q.length + 1) q
  let ls := as.flatMap letters
  let ms := bs.flatMap letters
  some (!(as ++ bs).any isStatement && !ws.isEmpty && !ws.any (·.isM) && said ws == said us && !ls.any ks.contains && !ls.isEmpty && ls.all ms.contains && ks.all ms.contains) : Option Bool)).getD false

/-- Whether all letters `ks` of a where-clause are the sets of phrases, `A` of `there is a real number $c$ such that $x\le c$ for all $x\in A$` and of `for every $x$ there is $y\in A$ with
$y>x$`: the clause says what is given. Not the ends of an interval, `for all $x\in(0,\delta)$`. -/
def areSetsOfPhrases (ks : List Codes) (main : Items) : Bool :=
  let sets := (phraseFormulas main).flatMap fun (ts, _) =>
    match splitTop (fun t => t == .cmd w!"in" || t == .cmd w!"subseteq" || t == .msym 58 || t == .cmd w!"colon") (bodyOf ts) with
    | some (_, _, r) => if r.any (·.tok == .msym 44) then [] else letters (formulaOf 0 r)
    | none => []
  ks.all sets.contains

/-- The finding for a claim where a letter of the where-clause is only the bound of a range or of a condition, `$a_n>0$ for all $n\ge N$, where $N$ is a positive integer`. -/
def unclearBoundOnly (k : Codes) : Codes :=
  let q := w!"$" ++ k ++ w!"$"
  w!"the words do not say whether this holds for some " ++ q ++ w!" or for every one: write `there is` in front (There is a positive integer $N$ such that $a_n>0$ for all $n\\ge N$), or introduce the letter in a sentence of its own (Let $N$ be a positive integer.)"

/-- Whether the letter `k` stands in a claim only as the bound of the range at its end or of its condition: `$a_n>0$ for all $n\ge k$`, `$f(x)>0$ for all $x\in(0,k)$`, `If $n\ge k$, then
$a_n>0$`. -/
def isBoundOnly (k : Codes) (main : Items) : Bool :=
  let named (is : Items) : Bool := (lettersIn is).contains k
  let bound (is : Items) : Bool := match is with
    | [.mt ts] => isStatement ts && (relationsIn ts).all (fun (l, t, r) =>
        let alone (s : List PTok) : Bool := (singles (formulaOf 0 (s.filter (·.tok != .msym 45)))).any (· == [k])
        if orderSign t then (!(letters (formulaOf 0 l)).contains k || alone l) && (!(letters (formulaOf 0 r)).contains k || alone r)
        else t == .cmd w!"in" && r.head?.any (fun t => t.tok == .msym 40 || t.tok == .msym 91) && r.any (·.tok == .msym 44)) && (relsOf ts).length ≤ 2
    | _ => false
  let claim := (after [ph!"then", ph!"hence", ph!"moreover", ph!"in particular"] main).getD main
  match ifParts main with
  | some (p, q) => !named q && bound p
  | none => match (List.range claim.length).reverse.find? fun j => (claim[j]?).any (·.key == w!"for") with
    | some j => !named (claim.take j) && bound (dropWords (claim.drop (j + 1)))
    | none => false
where
  /-- The formula of a range, without the words before it. -/
  dropWords (is : Items) : Items := is.dropWhile fun x => x.isIn [w!"all", w!"every", w!"each", w!"any", w!"integers", w!"integer", w!"real", w!"numbers", w!"number", w!"positive"]

/-- `If $G$ is cyclic, then $H\cap K$ is normal in $G$, where $H$ and $K$ are normal subgroups of a group $G$.`: the where-clause introduces the object `G` (`owners`) that the condition is
about, and so its letters come first for both. The claim says something of a term with all letters `ks` of the clause, or has them all on both sides of an equation (`$(ab)^2=a^2b^2$`): it is
about every value of them. `$a=b^2$` may say that there is such an element. -/
def aboutOwner (ks owners : List Codes) (main : Items) : Bool := ((do
  let r ← after [ph!"if"] ((after [ph!"then"] main).getD main)
  let (p, _, q) ← cut [ph!", then", ph!"then", ph!","] r
  let binds : List Codes := [w!"for", w!"every", w!"each", w!"all", w!"any", w!"some", w!"exists", w!"exist", w!"there", w!"no", w!"not", w!"or", w!"if", w!"whenever"]
  let whole (ts : List PTok) : Bool := ks.all (letters ts).contains
  if (lettersIn p).isEmpty || !(lettersIn p).all owners.contains || has binds p || has binds q then none
  match q with
  | .mt a :: ws =>
    some (if isStatement a then ws.isEmpty && !(relationsIn a).isEmpty && (relationsIn a).all fun (l, t, r) => t == .msym 61 && whole l && whole r
      else !ws.isEmpty && whole a && !(lettersIn ws).any ks.contains)
  | _ => none : Option Bool)).getD false

/-- Whether a sentence says that there is an object, with nothing that binds in front of these words, and the letters `ks` of its where-clause are what is given: `there is a prime $p>n$, where
$n$ is a positive integer`, `there is $c\in(a,b)$ with …`, `there is a divisor $d$ of $n$ with …`, `there is a real number $c$ with $a<c<b$`, where they say which objects are meant. In a
condition they stand beside the object, on its side of an equation (`$ax+by=1$`), in the modulus or as a bound, `$a\equiv r\pmod b$`, `$0\le r<b$`, `$p\mid n$`, or as the value of a term,
`$x^2=a$`, where they are any real numbers. `$n=2k$`, `$x^2=k$` and `$p=4k+1$` with integers may say that there is such a `k`. `known`: the letters in force; `words`: those of the
where-clause. -/
def boundsExistence (known ks : List Codes) (words : List Codes) (main : Items) : Bool := match main.findIdx? (·.key == w!"there") with
  | none => false
  | some j =>
    let front := main.take j
    let r := main.drop j
    let head := r.takeWhile fun x => !x.isIn [[44], w!"such", w!"with", w!"satisfying", w!"for", w!"that", w!"or"]
    let rest := r.drop head.length
    let binds : List Codes := [w!"every", w!"each", w!"all", w!"any", w!"for", w!"whenever", w!"when", w!"some", w!"no", w!"not", w!"unless", w!"or"]
    let names (ts : List PTok) (ls : List Codes) : Bool := (letters (formulaOf 0 ts)).any ls.contains
    -- (`there are integers $x$ and $y$`: the objects, each with the word before it)
    let formulas : List (Codes × List PTok) := (head.zip (head.drop 1)).filterMap fun (a, b) => match b with | .mt ts => some (a.key, ts) | _ => none
    let objects := formulas.zipIdx.filterMap fun ((w, ts), i) => if i == 0 || w == w!"and" then some ts else none
    let own := (objects.flatMap namedOf).eraseDups
    let given := objects.filter fun ts => (relsOf ts).all fun t => orderSign t || [Tok.cmd w!"in", .cmd w!"ne", .cmd w!"neq", .cmd w!"subseteq", .cmd w!"subset"].contains t
    -- (`a divisor $d$ of $n$`, `an element $x$ of $G$`. Not `an element of order $p$`.)
    let whose := (head.zip ((head.drop 1).zip (head.drop 2))).filterMap fun (a, o, b) => match a, b with
      | .mt _, .mt ts => if o.isIn [w!"of", w!"in"] then some ts else none
      | _, _ => none
    let bound (ts : List PTok) : Bool := (relsOf ts).all orderSign && (sidesOf ts).any fun s => (singles (formulaOf 0 s)).any fun ls => !ls.isEmpty && ls.all own.contains
    let first : List (List PTok) := match after [ph!"such that", ph!"with", ph!"satisfying"] rest with | some (.mt ts :: _) => if bound ts then [ts] else [] | _ => []
    let said (fs : List (List PTok)) : Bool := ks.all fun k => fs.any fun ts => names ts [k]
    let real := sayReal words
    let alone (s : List PTok) : Bool := (singles (formulaOf 0 s)).any fun ls => ls.length == 1 && ls.all ks.contains
    let about : List PTok × Tok × List PTok → Bool := fun (l, t, r) =>
      let both : Bool := (names l own && names l ks) || (names r own && names r ks)
      if !names l ks && !names r ks then true
      else if orderSign t || t == .cmd w!"ne" || t == .cmd w!"neq" then names l own || names r own
      else if t == .msym 61 then both || (real && ((alone l && names r own) || (alone r && names l own)))
      else if t == .cmd w!"equiv" then both || names (r.dropWhile fun t => ![Tok.cmd w!"pmod", .cmd w!"bmod", .cmd w!"mod"].contains t.tok) ks
      else (t == .cmd w!"mid" || t == .cmd w!"in") && names l own && !names l ks
    !has binds front && (lettersIn front).all (fun v => known.contains v || ks.contains v) && !own.isEmpty && !own.any ks.contains && !own.any known.contains &&
      (said (given ++ whose ++ first) || (!has (w!"if" :: binds) rest && head.all (fun x => match x with | .mt ts => !names ts ks || given.contains ts || whose.contains ts | _ => true) &&
        rest.all fun x => match x with
          | .mt ts => !names ts ks || (isStatement ts && (relationsIn ts).all about)
          | _ => true))

/-- The finding about a letter that a sentence introduces at its end, `where $k$ is an integer`, below words that bind: `every $x\in A$ satisfies $x=2k$, where $k$ is an integer` means
another `k` for each `x`, and the letters of a where-clause come first, for the whole sentence. Not where the letter stands in the words that bind (`every real number $x>k$ satisfies …`),
nor behind `can be written as` and `of the form`, which say that there is such a `k`, nor for a function or a sequence at all the letters that are bound (`usedAsMap`), nor for an arbitrary
number (`where $a$ is an arbitrary real number`). A constant of an assumption comes first (`Let $f$ be a function with $|f(x)|\le C$ for all $x$, where $C$ is a constant.`), and so does a
number that is one for all objects of its range (`isOneForAll`), or that a claim is about for each of its values (`holdsForEach`, `keepsProperty`, `boundsExistence`). -/
def whereBelow (known : List Codes) (toks : List PTok) : Option Codes := do
  let (ks, main) ← match Grammar.whereBinder toks with
    | some (_, main) =>
      let (heads, more) := whereNames toks
      some (if heads.any known.contains then [] else heads ++ more.filter (!known.contains ·), items (sentenceBody main))
    -- (`every $x\in A$ satisfies $x=2k$, $k\in\mathbb{Z}$`)
    | none => match (items (sentenceBody toks)).reverse with
      | .mt t :: .ot c :: r => if c.tok == .punct 44 && (introOf t).any (·.2.1 == 1) then some (namedOf t, r.reverse) else none
      | _ => none
  if ks.isEmpty || ks.any known.contains then none
  let hasWord (ws : List Codes) : Bool := (Grammar.whereBinder toks).any fun (letP, _) => letP.any fun t => (Grammar.textWord t).any ws.contains
  -- (`for all integers $m$ and $n$ with $m<n$ …, where $n$ is an integer`: the clause would introduce another `n`)
  -- (not `for all $x\in A$, $x\in B$`, where the last formula is the statement)
  if let some k := ks.find? fun k => (phraseNames main).contains (k, true) then
    if (Grammar.whereBinder toks).isNone || whereAtRange toks k then none else if !main.head?.any (·.isIn [w!"let", w!"fix"]) then return saidTwice k
  if hasWord [w!"arbitrary", w!"given"] then none
  let constant : Bool := hasWord [w!"constant", w!"constants"]
  -- (`$a_n>0$ for all $n\ge N$, where $N$ is a positive integer`)
  if let [k] := ks then
    if !main.head?.any (·.isIn [w!"let", w!"suppose", w!"assume"]) && !hasWord [w!"fixed", w!"any"] && isBoundOnly k main then return unclearBoundOnly k
  -- (`where $c$ is a fixed real number`: it depends on nothing)
  if (constant || hasWord [w!"fixed"]) && main.head?.any (·.isIn [w!"let", w!"suppose", w!"assume"]) then none
  let words : List Codes := match Grammar.whereBinder toks with | some (letP, _) => letP.filterMap Grammar.textWord | none => []
  let owners : List Codes := match Grammar.whereBinder toks with
    | some (letP, _) => ((lettersIn (items letP)).filter fun v => !ks.contains v && !known.contains v).eraseDups
    | none => []
  if isBoundForAll toks ks main || isOneForAll (sayReal words) ks main || keepsProperty ks main || areSetsOfPhrases ks main || aboutOwner ks owners main ||
      (!words.isEmpty && !constant && boundsExistence known ks words main) then none
  if has [w!"form", w!"written", w!"write", w!"expressed", w!"represented", w!"decomposed", w!"factored", w!"described", w!"called", w!"denote", w!"denotes", w!"denoted"] main then none
  let names' (x : Item) : Bool := match x with | .mt ts => (letters ts).any ks.contains | _ => false
  -- (`For $c>0$, define $f_c(x)\coloneqq x-c$, $x\in[0,1]$.`: the letters are the arguments of what the sentence defines)
  let defined : List Codes := (List.range main.length).flatMap fun k => match (main[k]? : Option Item) with
    | some (.mt ts) =>
      let eq : Bool := k ≥ 1 && (main[k - 1]?).any (·.isIn [w!"let", w!"define", w!"set", w!"put"])
      (match splitTop (fun t => t == .cmd w!"coloneqq" || (eq && t == .msym 61)) (bodyOf ts) with
      | some (l, _, _) => letters (formulaOf 0 l)
      | none => [])
    | _ => []
  if ks.all defined.contains then none
  if ks.all (usedAsMap (phraseLetters main) main) then none
  let p ← main.findIdx? names'
  let before := main.take p
  let behind := main.drop (p + 1)
  let hypothesis : Bool := main.head?.any (·.isIn [w!"suppose", w!"assume", w!"let", w!"if"])
  let ends (x : Item) : Bool := x.isIn ([[44], w!"we", w!"then", w!"there"] ++ verbWords)
  let universal : List Codes := [w!"every", w!"each", w!"all", w!"any"]
  -- (a word that binds, and the letter behind its phrase)
  let below : Bool := (List.range p).any fun b => (before[b]?).any fun x =>
    let since := before.drop (b + 1)
    -- (`Not every divisor of $n$, where $n$ is a prime, is even.`: also without a verb between them)
    -- (`Every group whose order is divisible by $p$ has an element of order $p$`: the first verb is one of the words that bind)
    let said : Bool := since.any (fun y => ends y && !y.isIn verbWords) ||
      (since.filter (·.isIn verbWords)).length > (if has [w!"whose", w!"that", w!"which"] since then 1 else 0)
    if x.isIn universal then said || (!constant && b > 0 && (before[b - 1]?).any (·.key == w!"not"))
    -- (`with exactly $n$ elements`: the letter is the number itself)
    else if x.isIn [w!"exactly", w!"precisely"] then !since.isEmpty
    else if x.isIn [w!"some", w!"exists", w!"exist", w!"infinitely", w!"finitely"] then true
    else if x.key == w!"there" then hypothesis || !(since.take 5).any (·.isIn [w!"no", w!"not"])
    else if x.key == w!"no" then hypothesis
    else if x.key == w!"if" then since.any (·.isIn [w!"then", [44]])
    else if x.key == w!"for" then (since.head?.any (·.isM) || bareRange since) && since.any (·.isIn [[44], w!"we"])
    else false
  -- (`$f(x)=2k$ for every $x$`)
  let ranged : Bool := (List.range behind.length).any fun b => (behind[b]?).any fun x =>
    let since := behind.drop (b + 1)
    (x.key == w!"for" && (since.head?.any (·.isIn universal) || bareRange since) || x.key == w!"whenever") && !since.any names'
  let sides : Bool := match cut iffWords main with
    | some (a, _, b) => a.any names' != b.any names'
    | none => false
  if !(below || ranged || sides) then none
  -- (`$(1+x)^n\ge1+nx$ for all $x\ge-1$, where $n$ is a positive integer`)
  let vs := (phraseLetters main ++ (lettersIn main).filter fun v => !known.contains v && !ks.contains v && v != w!"e").eraseDups
  let others : List Codes := [w!"let", w!"suppose", w!"assume", w!"some", w!"exists", w!"exist", w!"there", w!"infinitely", w!"finitely", w!"no", w!"not", w!"exactly", w!"precisely", w!"or"]
  if !has others main && holdsForEach known vs ks main then none
  some w!"the letters of `where $k$ is …` come first, for the whole sentence, and here they may depend on what stands before them (`every $x\\in A$ satisfies $x=2k$, where $k$ is an integer`): write `for some integer $k$`, or introduce the letter in a sentence of its own (Let $k$ be an integer.)"


/-! ### A range of its own for each statement -/

/-- The finding about a letter that a clause behind the range of an assumption bounds, `M` of `Suppose that $f(x)\le1$ for all $0\le x\le M$, where $M>0$.`: the range names it and nothing
else says what it is, so that the assumption may be about one `M` or about every one. So it is behind `there is` (`there is $c$ with $f(x)\le c$ for all $0\le x\le M$, where $M>0$`). Not where the
statement is about the letter too (`$f(x)\le f(y)$ for all $x\le y$, where $y>0$`), nor for an equation (`where $M=5$`), nor for a clause that says what sort of object the letter is (`where $M>0$
is a real number`), which comes first. -/
def whereOfRange (known : Codes → Bool) (toks : List PTok) : Option Codes :=
  let is := items (sentenceBody toks)
  let q (v : Codes) : Codes := w!"$" ++ v ++ w!"$"
  if !has [w!"where", w!"with"] is then none else
  (List.range is.length).findSome? fun k => do
    let some (Item.mt us) := is[k]? | none
    let clause ← match is.drop (k + 1) with
      | c :: w :: r => if c.key == [44] && w.key == w!"where" then some r else if c.key == w!"with" then some (w :: r) else none
      | _ => none
    let some (Item.mt ts) := clause.head? | none
    let rest := clause.drop 1
    if !(rest.isEmpty || rest.head?.any (·.key == [44])) || !isStatement ts || (relsOf ts).any (· == .msym 61) then none
    let front := is.take k
    let p ← (List.range front.length).reverse.find? fun j => (front[j]?).any (·.isIn [w!"for", w!"whenever"])
    let range := front.drop p
    if range.any (·.isIn ([[44], w!"where", w!"we", w!"there"] ++ verbWords)) then none
    let assumed : Bool := is.head?.any (·.isIn [w!"suppose", w!"assume"]) ||
      (is.head?.any (·.isIn [w!"if", w!"when", w!"whenever"]) && !has [w!"then", w!"we"] front)
    if !assumed && !has [w!"there"] (front.take p) then none
    let own := lettersIn range
    -- (the letter over which the range goes: in the middle of `0\le x\le M`, otherwise in front, `x\in[0,M]`)
    let behind := ((bodyOf us).dropWhile (!isRelTok ·.tok)).drop 1
    let over := letters (formulaOf 0 ((if (relsOf us).length == 2 then behind else bodyOf us).takeWhile (!isRelTok ·.tok)))
    let v ← (namedOf ts).find? fun v => (letters us).contains v && !over.contains v && !own.contains v && !known v
    let x ← over.find? fun x => !(letters ts).contains x && !known x
    let others := (is.take p ++ rest).filterMap fun i => match i with | .mt fs => some fs | _ => none
    if others.any fun fs => (argumentsOf (letters fs) fs).contains v then none
    some (w!"nothing says whether " ++ q v ++ w!" is one number or varies with " ++ q x ++ w!": the clause behind the range introduces it. Introduce it before (Let " ++ q v ++
      w!" be a real number.), or name both in the range (for all real numbers " ++ q x ++ w!" and " ++ q v ++ w!" with …)")

/-- The sentence with `for all $x$ with $\lvert x\rvert\le1$` for the range `for $\lvert x\rvert\le1$` behind a statement, where another statement has a range or a condition of its own about
the letter: `$\sin x\le x$ for all $x\ge0$ and $\cos x\ge0$ for $\lvert x\rvert\le1$`. The forms take only a bound (`for $x\le1$`) for words that introduce the letter, and put the other statement
under the range of the first one. So it is with two letters that the statement names, `$f(x)\le f(y)$ for $0\le x\le y$, and $f(x)\ge f(y)$ for $x\le y\le0$`. Not for a letter in force
(`known`), nor for one that words in front of the statements introduce (`For every real number $x$ we have …`, `If $x>0$, then …`), nor in a definition by cases. `onReals`: the letters and
symbols of functions that are defined on an interval. -/
def withOwnRanges (known : Codes → Bool) (toks : List PTok) (onReals : Codes → Bool := fun _ => false) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  let conds : List Codes := [w!"if", w!"whenever", w!"when", w!"unless", w!"provided"]
  let phrases : List Codes := [w!"for", w!"every", w!"each", w!"there", w!"no"]
  let parts : List Codes := [[44], [59], w!"and", w!"or", w!"but", w!"then", w!"that", w!"have", w!"while", w!"whereas", w!"hence", w!"so", w!"thus"]
  -- (behind a statement, not in front of one)
  let behind (k : Nat) : Bool := k > 0 && (is[k - 1]?).any fun i => !i.isIn (parts ++ conds)
  let nextOf (j : Nat) : List Codes := match (is.drop (j + 1)).find? (·.isM) with | some (.mt us) => letters us | _ => []
  let defines : Bool := is.head?.any (·.isIn [w!"let", w!"define", w!"set", w!"put", w!"write"])
  -- (`If $x>0$, then …`, `For every $x$ we have …`: the letter is in force. Not `If $f(x)\ge0$ for all $x\ge0$ and …, then …`)
  let inFront (v : Codes) : Bool := match is.findIdx? fun i => match i with | .mt us => (letters us).contains v | _ => false with
    | none => true
    | some i0 =>
      let before := is.take i0
      let words := before.reverse.takeWhile fun i => !i.isM && !i.isIn parts
      words.any (·.isIn (phrases ++ [w!"all", w!"any", w!"some", w!"let", w!"fix", w!"take", w!"given", w!"consider", w!"exists", w!"exist"])) ||
        (before.any (·.isIn (conds ++ [w!"since", w!"as", w!"because"])) &&
          !((List.range ((is.drop (i0 + 1)).takeWhile fun i => !i.isIn [[44], w!"then"]).length).any fun d =>
            (is[i0 + 1 + d]?).any (·.isIn (w!"for" :: conds)) && (nextOf (i0 + 1 + d)).contains v))
  let own (k : Nat) : Option Items := do
    let some (Item.mt ts) := is[k + 1]? | none
    if !(is[k]?).any (·.key == w!"for") || !behind k || !isStatement ts then none
    if defines && !has [w!"such", w!"satisfying", w!"with"] (is.take k) then none
    let new := (letters ts).filter (!known ·)
    let b := bodyOf ts
    if new.isEmpty || new.length > 3 || (new.length > 1 && b.any fun t => [w!"in", w!"notin", w!"subseteq", w!"subset"].any (t.tok == .cmd ·)) ||
      (b.zip (b.drop 1)).any (fun (a, c) => new.contains (symKey a) && [Tok.msym 40, .msym 95, .msym 39].contains c.tok) then none
    -- (`for $x\le1$` introduces its letter)
    let bound : Bool := match introOf ts with
      | some (xs, _, _) => (relsOf ts).length == 1 && new.all fun v => xs.any fun x => single (formulaOf 0 x) == some v
      | none => false
    let said := lettersIn ((is.take k).reverse.takeWhile fun i => !i.isIn parts)
    -- (`For $x>1$ we have $x^2>1$, and $x^2\le1$ for $\lvert x\rvert\le1$.`: a range in front and another one of the second statement)
    let again (v : Codes) : Bool := match is.findIdx? fun i => match i with | .mt us => (letters us).contains v | _ => false with
      | some i0 => (match is[i0]? with | some (.mt us) => isStatement us | _ => false) && (is.take i0).any (·.key == w!"for") &&
          (is.take i0).all (·.isIn [w!"for", w!"all", w!"every", w!"each", w!"any", w!"then", [44]]) &&
          (List.range (k - i0)).any fun d => (is[i0 + d]?).any (·.isIn [[44], [59]]) && (is[i0 + d + 1]?).any (·.isIn [w!"and", w!"but", w!"while", w!"whereas"])
      | none => false
    if bound || !new.all said.contains || new.any (fun v => inFront v && !again v) then none
    -- (not the condition of `$A$ if and only if $B$ for $\lvert x\rvert\le1$`, nor that of `is called good if $f(x)=0$ for $\lvert x\rvert\ge2$`)
    let condition (j : Nat) : Bool := (is[j]?).any (·.isIn conds) && behind j && !(is[j + 1]?).any (·.key == w!"and") && !(is[j - 1]?).any (·.key == w!"only") &&
      (match is[j + 1]? with | some (.mt us) => !new.any (argumentsOf (letters us) us).contains | _ => false) &&
      ((is.take (max j k)).drop (min j k)).any (·.isIn parts)
    let others := (List.range is.length).filter fun j => j != k && ((is[j]?).any (·.isIn phrases) || condition j) && !(j < k && !((is.take k).drop j).any (·.isM)) &&
      new.any (nextOf j).contains
    -- (`$A$ for $\lvert x\rvert\le1$ and $B$ for $\lvert x\rvert>1$` with one letter: each is about its own. Not behind a bound, `$A$ for $x>1$ and $B$ for $\lvert x\rvert\le1$`)
    let apart (j : Nat) : Bool := (is[j]?).any (·.key == w!"for") && match is[j + 1]? with
      | some (.mt us) => !(j < k && new.any (Flex.rangeOf (bodyOf us)).1.contains)
      | _ => false
    if !others.any (fun j => new.length > 1 || !apart j) then none
    -- (`$A$ for $u\notin I$ and $B$ for $u\in I$, that is, $C$ for every $u\in I$`: only the words behind `that is` name the letter with `every`, and they say the same again)
    let near := others.filter fun j => !(List.range (max j k - min j k)).any fun d => starts ph!", that is" (is.drop (min j k + d))
    let introduces (j : Nat) : Bool := match is[j + 1]? with
      | some (.mt us) => (match introOf us with
        | some (xs, _, _) => (relsOf us).length == 1 && new.all fun v => xs.any fun x => single (formulaOf 0 x) == some v
        | none => false)
      | _ => false
    if near.length < others.length && near.any (fun j => k < j && introduces j) && !near.any (fun j => new.length > 1 || !apart j) then none
    let p := posOf (is.drop k)
    -- (beside a condition, `$x^2\le1$ for $\lvert x\rvert\le1$ and $x^2>1$ if $x>1$`, it is one too)
    if new.length == 1 && others.all (fun j => k < j && condition j) then return say p ph!"if" ++ [.mt ts]
    -- (`for $2\le n\le4$`, `for $n\ne0$`: `for all $n$ with $2\le n\le4$` would not say what `n` is, and `for all $2\le n\le4$` does. Nor would `for all $n$ with $\lvert n\rvert\le3$`: these
    -- are integers. There the statement says it where it has the letter as an index or as an argument, `$a_n\le1$ for $\lvert n\rvert\le3$`, but not where the function has a real argument:
    -- `Let $f\colon[0,\infty)\to\mathbb{R}$ be a function with …`. `for all $n$ with $n=1,2,3$` is no phrase)
    let onInterval (g : Codes) : Bool := onReals g || is.any fun i => match i with
      | .mt us => (match splitTop (fun t => [Tok.cmd w!"colon", .msym 58].contains t) (bodyOf us) with
        | some (l, _, r) => (letters (formulaOf 0 l)).contains g && r.head?.any fun t => [Tok.msym 40, .msym 91].contains t.tok
        | none => false)
      | _ => false
    let valued : Bool := ((is.take k).reverse.takeWhile fun i => !i.isIn parts).any fun i => match i with
      | .mt us => new.any (argumentsOf ((letters us).filter fun g => !new.contains g && !onInterval g) us).contains
      | _ => false
    let isIndex : Bool := new.all Math.isIndexLetter && ((Math.simplify (b.length + 1) b).bind Grammar.readFormula).isSome
    let listed : Bool := relsOf ts == [.msym 61] && b.head?.any (new.contains <| symKey ·) && (withTop 0 b).any fun (t, top) => top && t.tok == .msym 44
    if listed || (isIndex && new.all (Flex.rangeOf b).1.contains) then return say p ph!"for all" ++ [.mt ts]
    let names ← new.mapM fun v => (b.find? fun t => symKey t == v).map fun t => fm p [t]
    let list := match names with
      | [x] => [x]
      | [x, y] => [x] ++ say p ph!"and" ++ [y]
      | x :: r => [x] ++ (r.dropLast.flatMap fun y => say p [[44]] ++ [y]) ++ say p ph!"and" ++ r.getLast?.toList
      | [] => []
    some (say p (if isIndex && !valued then ph!"for all integers" else ph!"for all") ++ list ++ say p ph!"with" ++ [.mt ts])
  let found := (List.range is.length).filterMap fun k => (own k).map (k, ·)
  if found.isEmpty then toks else
  flat (is.zipIdx.flatMap fun (i, n) => match found.find? (·.1 == n) with
    | some (_, q) => q
    | none => if found.any (·.1 + 1 == n) then [] else [i]) ++ toks.drop body.length

/-! ### A range behind several adjectives

`$f$ is positive and decreasing on $(0,\infty)$`: on this set, `f` is positive and decreasing. The grammar reads each adjective with the range that stands behind it, so the range is
written behind each of them. -/

/-- Words that say of a function how it is on a set: a range behind several of them is one of each. -/
def localWords : List (List Codes) :=
  [ph!"continuous", ph!"differentiable", ph!"continuously differentiable", ph!"twice differentiable", ph!"twice continuously differentiable", ph!"infinitely differentiable",
   ph!"infinitely often differentiable", ph!"smooth", ph!"analytic", ph!"real analytic", ph!"holomorphic", ph!"harmonic", ph!"subharmonic", ph!"superharmonic",
   ph!"uniformly continuous", ph!"absolutely continuous", ph!"lipschitz continuous", ph!"lipschitz", ph!"left continuous", ph!"right continuous", ph!"piecewise continuous",
   ph!"lower semicontinuous", ph!"lower semi continuous", ph!"upper semicontinuous", ph!"upper semi continuous", ph!"measurable", ph!"integrable", ph!"riemann integrable",
   ph!"lebesgue integrable", ph!"square integrable", ph!"locally integrable", ph!"locally bounded", ph!"bounded", ph!"unbounded", ph!"bounded above", ph!"bounded below", ph!"finite",
   ph!"increasing", ph!"decreasing", ph!"strictly increasing", ph!"strictly decreasing", ph!"weakly increasing", ph!"weakly decreasing", ph!"nondecreasing", ph!"non decreasing",
   ph!"nonincreasing", ph!"non increasing", ph!"monotone", ph!"monotonic", ph!"strictly monotone", ph!"strictly monotonic", ph!"convex", ph!"concave", ph!"strictly convex",
   ph!"strictly concave", ph!"affine", ph!"injective", ph!"one to one", ph!"constant", ph!"positive", ph!"negative", ph!"strictly positive", ph!"strictly negative", ph!"nonnegative",
   ph!"non negative", ph!"nonpositive", ph!"non positive", ph!"nonzero", ph!"non zero", ph!"nowhere zero", ph!"zero", ph!"nonvanishing", ph!"nonconstant"]

/-- Words that say something of a function as a whole: `$f$ is even and increasing on $[0,\infty)$` says nothing of evenness on a half line. -/
def globalWords : List (List Codes) := [ph!"even", ph!"odd", ph!"periodic", ph!"additive", ph!"surjective", ph!"onto", ph!"bijective", ph!"real valued", ph!"entire"]

/-- Words that say something of a function at a point. -/
def pointWords : List (List Codes) := [ph!"continuous", ph!"differentiable", ph!"continuously differentiable", ph!"twice differentiable", ph!"infinitely differentiable", ph!"smooth",
  ph!"analytic", ph!"holomorphic", ph!"left continuous", ph!"right continuous", ph!"lower semicontinuous", ph!"lower semi continuous", ph!"upper semicontinuous", ph!"upper semi continuous"]

/-- Words about the value at a point. -/
def valueWords : List (List Codes) := [ph!"positive", ph!"negative", ph!"nonnegative", ph!"non negative", ph!"nonpositive", ph!"non positive", ph!"strictly positive", ph!"strictly negative",
  ph!"zero", ph!"nonzero", ph!"non zero", ph!"finite", ph!"infinite"]

/-- A range behind the last of several words that are said of functions. -/
structure SharedRange where
  /-- The letters of the subject. -/
  names : List Codes
  /-- The domains that the sentence itself gives, `[0,1]` of `$f\colon[0,1]\to\mathbb{R}$` and of `a function on $[0,1]$ that is …`. -/
  domains : List (List PTok)
  range : List PTok
  /-- The sentence with the range behind each of the words; `none`: it is not clear to which of them it belongs. -/
  out : Option (List PTok)
  msg : Codes

/-- The words of a predicate without its hyphens and without `not`. -/
def plainWords (m : Items) : List Codes := (m.map (·.key)).filter fun w => ![[45], w!"not", w!"also", w!"moreover", w!"everywhere"].contains w

/-- The letters of the subject before a verb, and the domains that the sentence gives for them (`SharedRange`). -/
def subjectBefore (before : Items) : List Codes × List (List PTok) :=
  let domainOf (t : List PTok) : Option (List Codes × List PTok) := do
    let f ← mapName t
    let (_, _, sig) ← splitTop (fun t => t == .msym 58 || t == .cmd w!"colon") (bodyOf t)
    let (d, _, _) ← splitTop (fun t => [Tok.cmd w!"to", .cmd w!"rightarrow", .cmd w!"longrightarrow"].contains t) sig
    some (letters f, d)
  let maths := before.filterMap fun x => match x with | .mt t => some t | _ => none
  let subject : List (List PTok) := if before.getLast?.any (·.isM) then (listBefore before.reverse).1 else
    (maths.reverse.find? fun t => (mapName t).isSome || (single t).isSome).toList
  let names := (subject.flatMap fun t => match mapName t with | some f => letters f | none => letters t).eraseDups
  let signed := maths.filterMap domainOf
  let nounOn : List (List PTok) := match before.reverse with
    | t :: .mt e :: o :: _ => if t.isIn [w!"that", w!"which"] && o.key == w!"on" then [bodyOf e] else []
    | _ => []
  (names, (signed.filter fun (fs, _) => names.isEmpty || fs.any names.contains).map (·.2) ++ nounOn)

/-- Behind how many of the words of a predicate, joined with `joins`, its last list begins: a comma before `and`, `or` or `but` ends what stands before it, `A and B, and C`,
`A, and B and C`, if it is not the last comma of a list, `A, B, and C`. `false`: the words do not say where it begins, `A, B, and C and D`. -/
def lastList (joins : List Items) : Nat × Bool :=
  let ends (j : Items) : Bool := j.length == 2 && j.head?.any (·.key == [44]) && !j.any (·.key == w!"nor")
  match (List.range joins.length).reverse.find? fun i => (joins[i]?).any ends with
  | none => (0, true)
  | some i =>
    -- (the commas alone in front of it)
    let commas := ((joins.take i).reverse.takeWhile fun j => j.length == 1 && j.all (·.key == [44])).length
    if commas == 0 || (joins[i]?).any (·.any (·.key == w!"but")) then (i + 1, true)
    else if i + 1 < joins.length then (0, false)
    else if i == commas then (0, true)
    else if (joins[i - commas - 1]?).any ends then (i - commas, true)
    else (0, !(joins.take i).any ends)

/-- `$f$ is bounded, and increasing for $x>0$`, `$a^2$ is nonnegative, and positive if $a>0$`: the comma ends what stands before it, and the range or the condition at the end is one of the
words behind it alone. They get the subject and the verb, `$f$ is bounded, and $f$ is increasing for $x>0$`. `.error`: a finding, where the words do not say to which of them the condition
belongs, `is A, B, and C and D if E`, and where the subject is no formula. -/
def conditionOfLast (toks : List PTok) : Option (Except Codes (List PTok)) :=
  let body := sentenceBody toks
  let is := items body
  let openers : List Codes := [w!"for", w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided"]
  let joins : List Codes := [[44], w!"and", w!"or", w!"but"]
  let quantifiers : List Codes := [w!"every", w!"each", w!"all", w!"any", w!"some"]
  -- (words of another clause)
  let others : List Codes := verbWords ++ [w!"that", w!"which", w!"such", w!"where", w!"with", w!"then", w!"so", w!"since", w!"because", w!"both", w!"either", w!"neither", w!"nor", w!"we",
    w!"it", w!"they", w!"there", w!"only", w!"called", w!"said", w!"as", [58], [59]]
  let linking : List Codes := [w!"in", w!"moreover", w!"furthermore", w!"further", w!"also", w!"additionally", w!"addition", w!"particular", w!"fact", w!"hence", w!"thus", w!"therefore",
    w!"consequently", w!"accordingly", w!"finally", w!"conversely", w!"similarly", w!"likewise", w!"especially", w!"particularly", w!"again", w!"exactly", w!"precisely", w!"just"]
  -- the parts of a predicate, each with what joins it to the next one
  let rec parts : Nat → Items → List Items × List Items
    | 0, _ => ([], [])
    | f + 1, r =>
      let m := r.takeWhile fun i => !i.isIn joins
      let r' := r.drop m.length
      let j := r'.takeWhile (·.isIn joins)
      if j.isEmpty then ([m], []) else let (ms, js) := parts f (r'.drop j.length); (m :: ms, j :: js)
  -- (`and increasing`, `and a bijection`, `and equal to $0$`; not `and $g$ is …`, `and the function $g$ …`)
  let begins (m : Items) : Bool := match m.head? with
    | some (.wd w _) => [w!"a", w!"an", w!"equal"].contains w ||
        (!goesOn.contains w && !quantifiers.contains w && ![w!"the", w!"this", w!"these", w!"its", w!"their", w!"no", w!"hence", w!"thus", w!"therefore"].contains w)
    | _ => false
  (List.range is.length).findSome? fun v => do
    let verb ← is[v]?
    if v == 0 || !verb.isIn verbWords then none
    let r := is.drop (v + 1)
    let e ← r.findIdx? (·.isIn openers)
    -- (`a number for which …`; `and even if $a>0$, …`)
    if (r[e + 1]?).any (·.isIn [w!"which", w!"whom", w!"example", w!"instance"]) then none
    if e > 0 && (r[e - 1]?).any (·.key == w!"even") && (r.drop e).any (·.key == [44]) then none
    let subject ← is[v - 1]?
    let before := is.take (v - 1)
    -- (`$n^2$ is even if $n$ is even, and odd if $n$ is odd`: the verb of a condition, and the words behind the comma may be about the subject in front of it)
    let within : List Codes := openers ++ [w!"where", w!"which", w!"whose", w!"because", w!"since", w!"as", w!"while", w!"although"]
    if ((List.range before.length).reverse.find? fun i => (before[i]?).any (·.isIn within)).any fun i => i > 0 && !(before.drop (i + 1)).any (·.isIn [[44], w!"then"]) then none
    let named : Bool := match subject with
      | .mt t => !isStatement t && subjectStarts true before
      | i => i.isIn [w!"it", w!"they"] && opensSubject true before
    let again := w!"the comma ends what stands before it, and the condition at the end is one of the words behind it alone: name the subject there again (`$f$ is bounded, and $f$ is increasing for $x>0$`)"
    -- (`invariant for $T$`: the words need the formula)
    let next := r[e + 1]?
    let plain : Bool := (r[e]?).any (·.key == w!"for") && !(next.any fun i => i.isIn quantifiers || match i with | .mt t => isStatement t | _ => false)
    let refused (msg : Codes) : Option (Except Codes (List PTok)) := if plain then none else some (.error msg)
    let predicate := r.take e
    -- (`$a^2$ is nonnegative, and is positive if $a>0$`, `$f$ is bounded, and vanishes for $x>0$`: the subject alone)
    let second := predicate.findIdx? (·.isIn verbWords)
    if let some k := second then
      let front := predicate.take k
      let rest := predicate.drop (k + 1)
      let ends := (front.drop (front.length - 2)).map (·.key)
      let one (i : Item) : Bool := i.isIn singularVerbs
      if (predicate[k]?).any (fun w => w.key == w!"equal" || one w != one verb) || front.length < 3 || ![[[44], w!"and"], [[44], w!"or"], [[44], w!"but"]].contains ends ||
        (front.dropLast.dropLast ++ rest).any (fun i => i.isIn (others ++ [[44]]) || match i with | .mt t => isStatement t | _ => false) then none
      if !named then refused again else
      some (.ok (flat (is.take (v + 1 + k) ++ [subject] ++ r.drop k) ++ toks.drop body.length))
    else
    if !verb.isIn [w!"is", w!"are", w!"remains", w!"remain"] then none
    if predicate.any (fun i => i.isIn others || match i with | .mt t => isStatement t | _ => false) then none
    let (ms, js) := parts (predicate.length + 1) predicate
    if js.any (fun j => j.length > 2 || (j.length == 2 && !j.head?.any (·.key == [44]))) || ms.any (·.isEmpty) then none
    let (n, whole) := lastList js
    if (n == 0 && whole) || js.getLast?.any (·.all (·.key == [44])) then none
    let last := ms.drop n
    -- (`, and furthermore if $x>1$, then …`: the next statement)
    if last.any (·.all (·.isIn linking)) then none
    if !last.all begins || (whole && (ms.take n).any (·.any (·.key == w!"not"))) then none
    if !whole then refused w!"the condition at the end may be one of all the words before it or of the last ones alone: give each word a statement of its own (`$f$ is bounded, $f$ is positive, and $f$ is increasing for $x>0$`)" else
    if !named then refused again else
    let k := predicate.length - (last.foldl (fun n m => n + m.length) 0 + (js.drop n).foldl (fun n j => n + j.length) 0)
    some (.ok (flat (is.take (v + 1 + k) ++ [subject, verb] ++ r.drop k) ++ toks.drop body.length))

/-- The first range of a sentence that stands behind several words, `is A and B on $S$`, or behind the first of two (`later`), `is A on $S$ but not B`. -/
def sharedRange (later : Bool) (toks : List PTok) : Option SharedRange :=
  let body := sentenceBody toks
  let is := items body
  let ending := toks.drop body.length
  let stops : List Codes := [w!"on", w!"at", w!"and", w!"or", w!"nor", w!"but", w!"in", w!"of", w!"with", w!"without", w!"for", w!"to", w!"from", w!"by", w!"than", w!"if", w!"iff", w!"then", w!"when",
    w!"whenever", w!"unless", w!"a", w!"an", w!"the", w!"that", w!"which", w!"such", w!"as", w!"called", w!"said", w!"equal", w!"both", w!"either", w!"neither", w!"near", w!"over", w!"around",
    w!"every", w!"each", w!"all", w!"any", w!"some", w!"no", w!"there", w!"we", w!"it"] ++ verbWords
  let word (i : Item) : Bool := match i with | .wd w _ => !stops.contains w | .ot t => t.tok == .punct 45 | _ => false
  let quantifiers : List Codes := [w!"every", w!"each", w!"all", w!"any", w!"some"]
  let places : List Codes := [w!"the", w!"interval", w!"set", w!"point", w!"points", w!"closed", w!"open", w!"half", w!"of", w!"whole", w!"real", w!"line"] ++ quantifiers
  let denied (m : Items) : Bool := m.any (·.key == w!"not")
  -- the words up to the first of them with a range, each with what joins it to the next one
  let rec members : Nat → Items → Option (List (Items × Items) × Items × Items)
    | 0, _ => none
    | f + 1, r => do
      let m := r.takeWhile word
      if m.isEmpty then none
      let r' := r.drop m.length
      if r'.head?.any (·.isIn [w!"on", w!"at"]) then some ([], m, r') else
      let join := r'.takeWhile (·.isIn [[44], w!"and", w!"or", w!"nor", w!"but"])
      if join.isEmpty || join.length > 2 then none
      let (ms, last, rest) ← members f (r'.drop join.length)
      some ((m, join) :: ms, last, rest)
  -- (`start`: where the words begin, right behind the verb or behind another range, `is A on $S$, and B and C on $T$`)
  let at' (v start : Nat) : Option SharedRange := do
    let verb ← is[v]?
    let r := is.drop start
    let lead : Codes := match r with | i :: _ => if start == v + 1 && i.isIn [w!"both", w!"either", w!"neither"] then i.key else [] | [] => []
    let r := if lead.isEmpty then r else r.drop 1
    let (ms, last, rest) ← members 6 r
    let point := rest.head?.any (·.key == w!"at")
    let phrase := (rest.drop 1).takeWhile (·.isIn places)
    let .mt d ← rest[phrase.length + 1]? | none
    let range := rest.take (phrase.length + 2)
    let after' := rest.drop (phrase.length + 2)
    -- the subject, and the domains that the sentence gives
    let before := is.take v
    let maths := before.filterMap fun x => match x with | .mt t => some t | _ => none
    let (names, domains) := subjectBefore before
    if later then do
      -- (`is continuous on $[0,1]$ but not uniformly continuous`)
      if point || !ms.isEmpty || start != v + 1 then none
      let r ← after [ph!"but not", ph!", but not"] after'
      let m := r.takeWhile word
      if !(localWords.contains (plainWords last) && localWords.contains (plainWords m)) || (r.drop m.length).head?.any (·.isIn [w!"on", w!"at", w!"in", w!"near", w!"for", w!"of"]) then none
      some { names, domains, range := bodyOf d, out := none,
             msg := w!"the words behind `but not` have no range, and may be meant on the set before them or everywhere: write the set once more (`continuous on $[0,1]$ but not uniformly continuous on $[0,1]$`)" }
    else
    let (_, join) ← ms.getLast?
    -- (`is convex, nondecreasing on $[0,\infty)$ and Lipschitz on $[0,1]$`: a list, each with its own)
    if join.length == 1 && join.all (·.key == [44]) then none
    -- (`is continuous, and positive on $S$`, `is continuous, and positive and increasing on $S$`: the comma ends what stands before it)
    let (n, whole) := if ms.length == 1 && !lead.isEmpty then (0, true) else lastList (ms.map (·.2))
    let apart := ms.take n
    let ms := ms.drop n
    if ms.isEmpty then none
    let lw := plainWords last
    if (point && (denied last || !(pointWords ++ valueWords).contains lw)) || (!point && !localWords.contains lw) then none
    -- (`Let $f$ be continuous and differentiable on $(0,1)$.`: one phrase about a new letter)
    if lead.isEmpty && verb.key == w!"be" && v == 2 && is.head?.any (·.key == w!"let") && maths.all (fun t => (single t).isSome) && !denied last && !ms.any (denied ·.1) then none
    -- (0: the word is said of the whole function; 1: with the range; 2: not clear)
    let kind (m : Items) : Nat :=
      let w := plainWords m
      if point then (if pointWords.contains w then 1 else if valueWords.contains w then 2 else if localWords.contains w || globalWords.contains w then 0 else 2)
      else if globalWords.contains w then 0
      else if localWords.contains w && ![ph!"zero", ph!"constant"].contains lw then 1 else 2
    let kinds := ms.map fun (m, _) => kind m
    if kinds.all (· == 0) then none
    let joins := ms.flatMap (·.2)
    let either := lead == w!"either" || joins.any (·.key == w!"or")
    if either && joins.any (·.isIn [w!"and", w!"but"]) then none
    if (lead == w!"neither") != joins.any (·.key == w!"nor") then none
    -- (`on $[0,1]$ and $[2,3]$`)
    let more : Bool := match after' with
      | j :: .mt t :: _ => j.isIn [w!"and", w!"or", [44]] && !isStatement t && !(after'[2]?).any (·.isIn verbWords)
      | _ => false
    let withRange (m : Items) : Items := if kind m == 0 then m else m ++ range
    let out : Option Items :=
      if kinds.contains 2 || !whole || more || phrase.any (·.isIn quantifiers) then none
      else if either then match before.getLast? with
        | some (.mt t) => if verb.key != w!"is" || isStatement t || start != v + 1 || !subjectStarts true before.dropLast then none else
          let one (m : Items) : Items := [.mt t, verb] ++ withRange m
          some (before.dropLast ++ apart.flatMap (fun (m, j) => .mt t :: verb :: m ++ j) ++ ms.flatMap (fun (m, j) => one m ++ j) ++ one last ++ after')
        | _ => none
      else some (is.take start ++ (if lead == w!"neither" then say verb.pos [lead] else []) ++ apart.flatMap (fun (m, j) => m ++ j) ++
        ms.flatMap (fun (m, j) => withRange m ++ j) ++ last ++ range ++ after')
    some { names, domains, range := bodyOf d, out := out.map fun o => flat o ++ ending,
           msg := w!"the range at the end may belong to every word before it or to the last one alone: say it with each of them (`continuous on $S$ and positive on $S$`), or give each word a sentence of its own" }
  let verbs := (List.range is.length).filter fun v => v > 0 && (is[v]?).any (·.isIn [w!"is", w!"are", w!"be", w!"remains", w!"remain"])
  verbs.findSome? fun v =>
    -- (the words behind a range of the same verb)
    let stop := (((is.drop (v + 1)).findIdx? (·.isIn (verbWords ++ [w!"if", w!"iff", w!"then", w!"that", w!"which", w!"we", w!"it", [59]]))).map (· + v + 1)).getD is.length
    let more := (List.range stop).filter fun s => s > v + 3 && (is[s]?).any word && (is[s - 1]?).any (·.isIn [[44], w!"and", w!"but"]) &&
      (let p := if (is[s - 2]?).any (·.key == [44]) then s - 3 else s - 2
       (is[p]?).any (·.isM) && (((is.take p).drop (v + 1)).reverse.dropWhile (·.isIn places)).head?.any (·.isIn [w!"on", w!"at"]))
    ((v + 1) :: more).findSome? (at' v)

/-- The set behind the second of two statements about one function, `$f$ is increasing or $f$ is decreasing on $[0,1]$`, where the first one has none: it may be meant for both of them.
Not where a comma parts the two, nor where the words of the first say something of the function as a whole (`$f$ is even and $f$ is increasing on $[0,\infty)$`). -/
def rangeOfSecond (toks : List PTok) : Option SharedRange :=
  let is := items (sentenceBody toks)
  let verbs : List Codes := [w!"is", w!"are", w!"be", w!"remains", w!"remain"]
  let takes : List Codes := [w!"attains", w!"attain", w!"vanishes", w!"vanish", w!"takes", w!"take", w!"assumes", w!"assume"]
  let joins : List Codes := [w!"and", w!"or", w!"but"]
  let ends : List Codes := joins ++ verbWords ++ takes ++ [[44], [59], w!"at", w!"if", w!"iff", w!"for", w!"that", w!"which", w!"then", w!"when", w!"whenever", w!"unless", w!"where", w!"with"]
  let places : List Codes := [w!"the", w!"interval", w!"set", w!"closed", w!"open", w!"half", w!"of", w!"whole", w!"real", w!"line", w!"every", w!"each", w!"all", w!"any", w!"some"]
  -- (`and it is convex`, `and the function $f$ is convex`: the next statement)
  let subjects : List Codes := [w!"it", w!"they", w!"the", w!"this"]
  let word (i : Item) : Bool := !i.isM && !i.isIn (w!"on" :: subjects ++ ends)
  -- the words of a statement, `increasing and strictly positive`
  let rec said : Nat → Items → List Items × Items
    | 0, r => ([], r)
    | f + 1, r =>
      let m := r.takeWhile word
      if m.isEmpty then ([], r) else
      match r.drop m.length with
      | j :: rest => if j.isIn joins && rest.head?.any word then (let (ms, r') := said f rest; (m :: ms, r')) else ([m], j :: rest)
      | [] => ([m], [])
  let tokens (t : List PTok) : List Tok := ((mapName t).getD (bodyOf t)).map (·.tok)
  let at' (v : Nat) : Option SharedRange := do
    let verb ← is[v]?
    if v == 0 || !verb.isIn verbs then none
    let r := is.drop (v + 1)
    let (ms, r) := said 6 (if r.head?.any (·.isIn [w!"both", w!"either"]) then r.drop 1 else r)
    if !(ms.any fun m => localWords.contains (plainWords m)) || !r.head?.any (·.isIn joins) then none
    -- the second one: about the same function, `it`, or without a subject
    let r := r.drop 1
    let before := is.take v
    let (names, domains) := subjectBefore before
    let lead := r.takeWhile fun i => i.isM || i.isIn [[44], w!"and", w!"the", w!"function", w!"functions", w!"map", w!"maps", w!"both", w!"it", w!"they"]
    let forms := lead.filterMap fun x => match x with | .mt t => some t | _ => none
    let r := r.drop lead.length
    -- (`$f$ is increasing and $f(x)>0$ on $[0,1]$`)
    let formula : Option Items := match lead with
      | [.mt t] => if isStatement t && names.length == 1 && (letters ((bodyOf t).takeWhile (!isRelTok ·.tok))).head? == names.head? &&
            !(bodyOf t).any (fun p => p.tok == .msym 39 || p.tok == .cmd w!"prime") then some r else none
      | _ => none
    let rest ← formula <|> do
        if !(forms.isEmpty || forms.map tokens == (listBefore before.reverse).1.map tokens) then none
        let verb ← r.head?
        if verb.isIn takes then
          let k ← r.findIdx? (·.key == w!"on")
          if ((r.take k).drop 1).any (·.isIn ends) then none
          some (r.drop k)
        else if verb.isIn verbs then
          let (ms, r) := said 6 (r.drop 1)
          if !(ms.getLast?.any fun m => (localWords ++ globalWords).contains (plainWords m)) then none
          some r
        else none
    if !rest.head?.any (·.key == w!"on") then none
    let phrase := (rest.drop 1).takeWhile (·.isIn places)
    let .mt d ← rest[phrase.length + 1]? | none
    some { names, domains, range := bodyOf d, out := none,
           msg := w!"the set at the end may belong to both statements or to the last one alone: write the set of each (`$f$ is increasing on $[0,1]$ or $f$ is decreasing on $[0,1]$`, `$f$ is convex on $\\mathbb{R}$ and $f$ is increasing on $[0,1]$`)" }
  (List.range is.length).findSome? at'

/-- Whether a sentence begins with words that the grammar leaves out although they may say where the claim after them holds: `For continuous functions, …`,
`For almost all points, …`, `For the negative numbers, …`, `For the second case, …`, `With high probability, …`, `With $f$ continuous and bounded, …`. Not the
name of something, `For Gini's gamma, …`, `For the footrule, …`, nor words about the text, `With the notation above, …`. `proof`: in a proof, `with` also names
what a step uses (`With the Markov operator of $C$, this gives …`). -/
def restrictingFront (toks : List PTok) (proof : Bool := false) : Bool :=
  let rec lead : Nat → Items → Items
    | 0, is => is
    | f + 1, is => match after ([ph!"then", ph!"hence", ph!"consequently"] ++ joins ++ places) is with
      | some r => lead f (dropComma r)
      | none => is
  let is := lead 4 (items (sentenceBody toks))
  match is.findIdx? (·.key == [44]) with
  | none => false
  | some i =>
    let q := (is.take i).drop 1
    let ws : List Codes := q.filterMap fun x => match x with | .wd w _ => some w | _ => none
    if proof && has [w!"suppose", w!"assume", w!"let"] (is.drop i) then false
    else if is.head?.any (·.key == w!"for") then
      ws.length == q.length && !ws.isEmpty &&
        (((ws.getLast?.bind Grammar.DefForm.singular).isSome &&
          !ws.head?.any [w!"the", w!"these", w!"those", w!"both", w!"every", w!"each", w!"all", w!"any", w!"some", w!"no", w!"a", w!"an"].contains) ||
        (ws.head?.any [w!"the", w!"these", w!"those"].contains && (ws.any [w!"case", w!"cases"].contains ||
          ws.getLast?.any [w!"numbers", w!"integers", w!"reals", w!"values", w!"elements", w!"points", w!"indices", w!"primes"].contains)))
    else if is.head?.any (·.key == w!"with") && proof && !ws.any (Grammar.wPartial ++ [w!"excluded", w!"omitted", w!"removed", w!"exception", w!"exceptions",
        w!"probability", w!"restricted"]).contains then false
    else if is.head?.any (·.key == w!"with") then
      ws.length ≥ 2 && !q.any (fun x => match x with | .mt ts => isStatement ts | _ => false) &&
        !ws.any [w!"notation", w!"notations", w!"definition", w!"definitions", w!"convention", w!"conventions", w!"terminology", w!"abbreviation",
          w!"abbreviations", w!"above", w!"below", w!"before", w!"choice", w!"choices", w!"help", w!"aid"].contains
    else false

/-! ### Headings

A proof with several parts names them at the beginning of a paragraph: `\textbf{Case 2.}`, `Step 2:`, `\emph{Proof of (b).}`, `(b)`, `($\Rightarrow$)`. What is
assumed in one part does not hold in the next one (`Compile.St.heading`). -/

/-- A heading with which a sentence begins: its sort and its number (`[case, 2, 1]`), the condition that a case has in its heading (`Case $x>0$.`), and what follows
the heading in the sentence. -/
structure Head where
  label : List Codes
  cond : Items := []
  rest : Items

/-- The parts of a number in a heading, `2`, `2a`, `ii`, `b`, `two`. -/
def numberParts (i : Item) : Option (List Codes) := match i with
  | .wd w _ =>
    let ds := w.takeWhile fun c => 48 ≤ c && c ≤ 57
    let r := w.drop ds.length
    match [w!"one", w!"two", w!"three", w!"four", w!"five", w!"six"].findIdx? (· == w) with
    | some k => some [[49 + k]]
    | none =>
      if ds.isEmpty then (if w.length == 1 || (w.length ≤ 4 && w.all [105, 118, 120].contains) then some [w] else none)
      else if ds.length ≤ 2 && r.length ≤ 1 then some (if r.isEmpty then [ds] else [ds, r]) else none
  | _ => none

/-- The number at the beginning, `2`, `2.1`, `2(a)`, `(ii)`, and what follows it. -/
def headNumber : Nat → Items → List Codes × Items
  | 0, is => ([], is)
  | f + 1, is =>
    let one : Option (List Codes × Items) := match is with
      | o :: n :: c :: r => if o.key == [40] && c.key == [41] then (numberParts n).map (·, r) else (numberParts o).map (·, n :: c :: r)
      | o :: r => (numberParts o).map (·, r)
      | [] => none
    match one with
    | none => ([], is)
    | some (ns, r) =>
      -- (`2.1`: this period belongs to the number)
      let deeper : Option Items := match r with
        | d :: n :: _ =>
          if d.key == [40] then some r
          else if d.key == [46] && (match n with | .wd (c :: _) _ => 48 ≤ c && c ≤ 57 | _ => false) then some (r.drop 1) else none
        | _ => none
      match deeper.map (headNumber f) with
      | some (m :: ms, r') => (ns ++ m :: ms, r')
      | _ => (ns, r)

/-- What follows a heading that ends here, with its period, with a colon or a dash, or with the sentence. -/
def headEnds (is : Items) : Option Items := match is with
  | [] => some []
  | i :: r => if i.key == [46] || i.key == [58] then some r else
    if starts [[45], [45]] is then some (is.dropWhile (·.key == [45])) else none

/-- The sort of the part that a sign in front of a sentence names, `$\Rightarrow$`, `$(\Leftarrow)$`, `$\subseteq$`. -/
def signSort (i : Item) : Option Codes := match i with
  | .mt ts => match (bodyOf ts).filter fun t => t.tok != .msym 40 && t.tok != .msym 41 with
    | [⟨.cmd n, _, _⟩] =>
      if [w!"Rightarrow", w!"Longrightarrow", w!"implies", w!"Leftarrow", w!"Longleftarrow", w!"impliedby"].contains n then some w!"direction"
      else if [w!"subseteq", w!"subset", w!"supseteq", w!"supset"].contains n then some w!"inclusion"
      else if [w!"le", w!"leq", w!"ge", w!"geq"].contains n then some w!"bound" else none
    | _ => none
  | _ => none

/-- The words that name a part of a proof: the direction of an equivalence, existence and uniqueness, … -/
def partWords : List (Codes × List (List Codes)) := [
  (w!"direction", [ph!"necessity", ph!"sufficiency", ph!"if", ph!"only if", ph!"if part", ph!"only if part", ph!"if direction", ph!"only if direction",
    ph!"forward direction", ph!"backward direction", ph!"converse direction", ph!"other direction", ph!"converse", ph!"first direction", ph!"second direction",
    ph!"first implication", ph!"second implication", ph!"converse implication"]),
  (w!"existence", [ph!"existence", ph!"uniqueness", ph!"existence part", ph!"uniqueness part"]),
  (w!"inclusion", [ph!"first inclusion", ph!"second inclusion", ph!"reverse inclusion", ph!"converse inclusion", ph!"other inclusion"]),
  (w!"map", [ph!"injectivity", ph!"surjectivity", ph!"injective", ph!"surjective"]),
  (w!"order", [ph!"reflexivity", ph!"symmetry", ph!"antisymmetry", ph!"transitivity"]),
  (w!"bound", [ph!"lower bound", ph!"upper bound", ph!"upper estimate", ph!"lower estimate"])]

/-- Whether a word is written with a capital letter. -/
def Item.isCapital (i : Item) : Bool := match i with
  | .wd _ ⟨.word (c :: _), _, _⟩ => 65 ≤ c && c ≤ 90
  | _ => false

/-- The heading with which a sentence begins. `marked`: the source sets the first words apart (`\emph{Monotonicity.}` at the beginning of a paragraph). -/
def headOf (marked : Bool) (is : Items) : Option Head :=
  -- (`The ``if'' part.`)
  let front := is.takeWhile fun i => i.key != [46] && i.key != [58]
  let bare : Items := (front.filter fun i => i.key != [34] && i.key != [96]).map fun i => match i with
    | .wd w p => .wd (w.reverse.dropWhile (· == 39)).reverse p
    | i => i
  let words := if front.length > 12 then is else ((after [ph!"the"] bare).getD bare) ++ is.drop front.length
  let ended (label : List Codes) (r : Items) : Option Head := (headEnds r).map ({ label, rest := · })
  let number (ns : List Codes) : List Codes := match ns with
    | n :: _ => (if n.all [105, 118, 120].contains then w!"roman" else if n.any (· < 58) then w!"digit" else w!"letter") :: ns
    | [] => []
  let case (sort : Codes) (r : Items) : Option Head :=
    let (ns, r) := headNumber 4 r
    ended (sort :: ns) r <|> match r with
      -- (`Case $x>0$ and $y>0$.`)
      | .mt _ :: _ =>
        let cond := r.takeWhile fun i => i.isM || i.isIn [[44], w!"and", w!"or"]
        (headEnds (r.drop cond.length)).map ({ label := sort :: ns, cond, rest := · })
      -- (`Case 1 ($x>0$).`)
      | o :: r' =>
        let cond := r'.takeWhile (·.key != [41])
        if o.key == [40] && cond.any (·.isM) then (headEnds (r'.drop (cond.length + 1))).map ({ label := sort :: ns, cond, rest := · }) else none
      | [] => none
  let ordinal : Option (Nat × Items) := match words with
    | o :: r => ([w!"first", w!"second", w!"third", w!"fourth", w!"fifth", w!"sixth"].findIdx? (· == o.key)).map (·, r)
    | [] => none
  -- (a sentence of its own: not `(b) follows from (a)`)
  let begins (r : Items) : Bool := match r with
    | [] => true
    | i :: _ => i.isM || i.isCapital
  let labelled : Option Head := match is with
    | o :: n :: c :: r =>
      if o.key != [40] || c.key != [41] then none else
      match signSort n with
      | some s => ended [s] r <|> (if begins r then some { label := [s], rest := r } else none)
      | none => (numberParts n).bind fun ns =>
        -- (`(a) $\Rightarrow$ (b).`)
        let r := match r with
          | s :: o' :: n' :: c' :: r' =>
            if ((signSort s).isSome || s.key == w!"implies") && o'.key == [40] && c'.key == [41] && (numberParts n').isSome && (headEnds r').isSome then r' else r
          | _ => r
        ended (number ns) r <|> (if begins r then some { label := number ns, rest := r } else none)
    | _ => none
  let signed : Option Head := match is with
    | i :: r => (signSort i).bind fun s => ended [s] r <|> (if r.head?.any (·.isCapital) then some { label := [s], rest := r } else none)
    | [] => none
  let ofPart : Option Head := do
    let kinds : List (List Codes) := [ph!"part", ph!"item", ph!"statement", ph!"assertion", ph!"property", ph!"point", ph!"theorem", ph!"lemma", ph!"proposition",
      ph!"corollary", ph!"claim"]
    let r ← after ([ph!"proof of", ph!"proof for", ph!"proof of the", ph!"ad"].flatMap fun p => (kinds ++ [[]]).map (p ++ ·)) words <|> after (kinds.take 6) words
    match r with
    | .ot ⟨.ref _ _, _, _⟩ :: r' => ended [w!"digit", w!"@ref"] r'
    | o :: .ot ⟨.ref _ _, _, _⟩ :: c :: r' => if o.key == [40] && c.key == [41] then ended [w!"digit", w!"@ref"] r' else none
    | _ => match headNumber 1 r with
      | ([], _) => (after [ph!"proof of the claim"] words).bind (ended [w!"claim"])
      | (ns, r') => ended (number ns) r'
  let counted (sort : Codes) (r : Items) : Option Head := match headNumber 4 r with
    | ([], _) => none
    | (ns, r') => ended (sort :: ns) r'
  let named : Option Head := partWords.findSome? fun (s, ps) => ps.findSome? fun p => (after [p] words).bind (ended [s])
  let own : Option Head :=
    ((after [ph!"base case", ph!"initial case", ph!"induction base", ph!"base", ph!"induction start", ph!"induction step", ph!"inductive step"] words).bind (case w!"induction")) <|>
    ((after [ph!"case"] words).bind (case w!"case")) <|> ((after [ph!"subcase"] words).bind (case w!"subcase")) <|>
    (ordinal.bind fun (k, r) => (after [ph!"case"] r).bind (ended [w!"case", [49 + k]])) <|>
    ((after [ph!"step"] words).bind (counted w!"step")) <|> ((after [ph!"claim"] words).bind (counted w!"claim")) <|>
    labelled <|> signed <|> ofPart <|> named
  own <|> if marked then some { label := [w!"words"], rest := [] } else none

/-- Whether a heading is that of a case: what is introduced in the case ends with it. -/
def Head.isCase (h : Head) : Bool := [w!"case", w!"subcase", w!"induction"].contains (h.label.headD [])

/-- Whether everything that a part assumes ends with it. A step can assume something for the rest of the proof (`Step 1. Without loss of generality, assume that …`). -/
def Head.isWhole (h : Head) : Bool := ![w!"step", w!"claim", w!"words"].contains (h.label.headD [])

/-- Whether a heading is only a mark, `(b)`, `(ii)`. -/
def Head.isMark (h : Head) : Bool := [w!"letter", w!"roman", w!"digit"].contains (h.label.headD [])

/-- The heading in the label of an item, `\item[$\Rightarrow$] Suppose that …`, `\item[(i)$\Rightarrow$(ii)]`, `\item[Step 1:]`: as it is without the brackets. A mark alone, `[(a)]`, is
no heading. -/
def headOfLabel (is : Items) : Option Head := match is with
  | o :: r =>
    let label := r.takeWhile (·.key != [93])
    if o.key != [91] || label.length == r.length || label.length > 12 then none else
    let said := (label.filter fun i => ![[34], [96], [39], [39, 39]].contains i.key).reverse.dropWhile fun i => i.key == [46] || i.key == [58]
    (headOf false (said.reverse ++ [.ot (Flex.period (posOf is))])).bind fun h =>
      if h.rest.isEmpty && (!h.isMark || said.any (·.isM)) then some { h with rest := r.drop (label.length + 1) } else none
  | [] => none

def dropPeriod (is : Items) : Items := match is.getLast? with
  | some i => if i.key == [46] then is.dropLast else is
  | none => is

/-- Whether a sentence consists of a condition, as it stands behind the heading of a case: `$x>0$.`, `$x>0$ and $y>0$.`, `$n$ is even.`; not one with a reason or a
consequence. -/
def conditionAlone (is : Items) : Bool :=
  let is := dropPeriod is
  let formulas := is.filterMap fun i => match i with | .mt ts => some ts | _ => none
  let verbs : List Codes := [w!"is", w!"are", w!"has", w!"have", w!"divides", w!"does", w!"do", w!"lies"]
  is.head?.any (·.isM) && !is.any (fun i => match i with | .ot ⟨.ref _ _, _, _⟩ => true | _ => false) &&
    if is.all (fun i => i.isM || i.isIn [[44], w!"and", w!"or", w!"but"]) then is.getLast?.any (·.isM) && formulas.any isStatement
    else is.length ≤ 10 && is[1]?.any (·.isIn ([[44], w!"and"] ++ verbs)) && !(formulas.any isStatement) && has verbs is &&
      !has [w!"since", w!"because", w!"hence", w!"thus", w!"therefore", w!"so", w!"then", w!"we", w!"which", w!"that", w!"if", w!"for", w!"where", w!"this", w!"also",
        w!"clearly", w!"obviously", w!"trivially", w!"as", w!"assumption", w!"hypothesis", w!"definition", w!"construction", w!"again", w!"now", w!"thereby", w!"indeed",
        w!"whenever", w!"when", w!"done", w!"trivial", w!"obvious", w!"clear"] is

/-- Whether a formula alone says of one letter how large it is, `$n=1$.`, `$n\ge2$.`: the condition of the base case of an induction, and not a claim there. -/
def boundsLetter (is : Items) : Bool := match dropPeriod is with
  | [.mt ts] => match bodyOf ts with
    | t :: r :: rest => !(symKey t).isEmpty && isRelTok r.tok && !rest.isEmpty && rest.length ≤ 3 && rest.all fun p => match p.tok with
      | .mnum _ | .mvar _ | .msym 43 | .msym 45 => true
      | _ => false
    | _ => false
  | _ => false

/-- Whether a sentence begins like a condition behind the heading of a case, and can as well be a claim: `$x\ge0$, that is, $x=|x|$.`, `Both numbers are positive.` -/
def mayBeCondition (is : Items) : Bool :=
  is.head?.any (fun i => i.isM || i.isIn [w!"the", w!"both", w!"neither", w!"either", w!"all", w!"no", w!"every", w!"each", w!"at", w!"exactly", w!"none"]) &&
    !has [w!"since", w!"because", w!"hence", w!"thus", w!"therefore", w!"so", w!"then", w!"by"] is

/-- Whether a sentence begins with a formula that is a statement and goes on with what follows from it, `$x\ge0$, so $x^3\ge0$.`: behind the heading of a case, this
formula is its condition. `induction`: behind `Base case.`, where a claim about numbers can stand there too (`$1^2=1$, so …`). -/
def conditionFront (induction : Bool) (is : Items) : Bool := match is with
  | .mt ts :: r =>
    let drop (ws : List Codes) (r : Items) : Items := match r with | i :: r' => if i.isIn ws then r' else r | [] => r
    let r := drop [w!"and"] (drop [[44], [59]] r)
    isStatement ts && (!induction || boundsLetter [.mt ts]) &&
      r.head?.any (·.isIn [w!"so", w!"hence", w!"thus", w!"therefore", w!"then", w!"whence", w!"consequently", w!"which", w!"that", w!"where", w!"thereby", w!"since",
        w!"because", w!"we"])
  | _ => false

/-- Whether a sentence announces the cases that follow it, `We distinguish two cases:`, `There are three possibilities.` -/
def announcesCases (is : Items) : Bool :=
  has [w!"cases", w!"possibilities", w!"subcases"] is &&
    !has [w!"both", w!"either", w!"each", w!"every", w!"these", w!"those", w!"any", w!"other", w!"remaining"] is &&
    has [w!"distinguish", w!"consider", w!"are", w!"treat", w!"separate", w!"separately", w!"splits", w!"split", w!"discuss", w!"argue", w!"proceed", w!"distinction",
      w!"analysis", w!"following", w!"divide", w!"study"] is

/-! ### Sentences in front of a list

The items behind `We call $f$ tame if` say when `f` is tame, and those behind `Suppose that one of the following conditions is satisfied:` are conditions. The items behind `We
have the following properties:` are statements. Where the sentence in front of a list is not read, only these are read. -/

/-- The words of a sentence that only announces the statements behind it. -/
def announcingWords : List Codes :=
  ph!"we have has had now then the a an following follows below next here there it this that these those its our their" ++
  ph!"properties property statements statement facts fact claims claim results result assertions assertion relations relation inequalities inequality identities identity equalities equality equations equation" ++
  ph!"estimates estimate bounds bound formulas formula formulae observations observation remarks remark consequences consequence conclusions conclusion conditions condition implications implication" ++
  ph!"theorems theorem lemmas lemma propositions proposition corollaries corollary definitions definition notation notations conventions convention terminology rules" ++
  ph!"hold holds prove show establish verify check derive deduce obtain get conclude see find note notice observe recall record collect summarize summarise list state know use fix argue proceed proceeds" ++
  ph!"consist consists divide divided split splits organize organized structured are is can will shall imply implies yield yields give gives mean means shows proves establishes true valid" ++
  ph!"satisfied fulfilled met satisfies satisfy enjoys enjoy possesses possess fulfils fulfills fulfil fulfill obeys obey be been" ++
  ph!"moreover furthermore in particular addition additionally hence thus therefore so consequently accordingly also finally first firstly second secondly further indeed similarly again altogether" ++
  ph!"to by and of as from using via together both all each clearly obviously immediately easily directly order turn separately more precisely into for about on concerning throughout" ++
  ph!"two three four five six seven eight nine ten several some many main basic elementary simple useful important well known standard additional other key central crucial fundamental general special" ++
  ph!"proof proofs part parts step steps stage stages section sections paper article work text chapter appendix rest remainder present contribution contributions goal goals aim aims purpose outline plan"

/-- Whether the words of a sentence only announce the statements of a list behind it: `We prove the following statements:`, `The function $f$ has the following properties:`, `The
following holds for $f$:`. Not `For every $x\in A$ we have the following:`, whose range is one of the items too. -/
def announcesStatements (is : Items) : Bool :=
  let nouns : List Codes := ph!"properties property statements statement facts fact claims claim results result assertions assertion relations relation inequalities inequality identities identity estimates estimate bounds bound"
  let other : List Codes := ph!"equivalent false wrong incorrect contradictory open possible impossible alternative hypothetical conjectural unproved contrary opposite"
  -- (`before`: what stands before the place, the nearest first)
  let rec go : Items → Items → Bool
    | _, [] => true
    | before, i :: rest =>
      let object : Bool := match i with
        | .mt ts => !isStatement ts && !isSignature ts && (match before with
          | [] => true
          | a :: r => a.isIn ([44] :: ph!"that for of about on concerning and then both hence thus so therefore") ||
              (r.take 2).any fun b => b.key == w!"the")
        | .ot p => (match p.tok with | .ref _ _ => true | .punct c => [44, 45, 46, 58].contains c | _ => false)
        | .wd w _ => announcingWords.contains w ||
          -- (`the tame function $f$`)
          (match before, rest with
            | a :: r, j :: rest' => (a.key == w!"the" && (j.isM || rest'.head?.any (·.isM))) || (r.head?.any (·.key == w!"the") && j.isM) ||
              -- (`the following remarkable properties`)
              (a.key == w!"following" && j.isIn nouns && !other.contains w)
            | _, _ => false)
      object && go (i :: before) rest
  !is.isEmpty && go [] is &&
    (!has ph!"condition conditions" is || has ph!"satisfied fulfilled met hold holds true valid satisfies satisfy enjoys fulfils fulfills fulfil fulfill obeys obey" is)

/-- What a list behind a sentence is to it: the sentence is complete (`apart`), its words only announce the statements of the list or the cases in it, or the list may be a part of what
it says, as also a display behind it may be (`shown`), where it ends with a full stop: `The following conditions are satisfied. \[ … \]`. -/
inductive ListFront where
  | apart | statements | cases
  | part (shown : Bool)

def listFront (toks : List PTok) : ListFront :=
  let is := items toks
  let last := toks.reverse.find? fun p => match p.tok with
    | .ref .label _ | .rbrace | .finish _ | .mclose | .punct 41 => false
    | _ => true
  let closed : Bool := last.any fun p => [Tok.punct 46, .msym 46, .punct 33, .punct 63].contains p.tok
  if announcesCases is then .cases
  else if closed && !has ph!"following follows below" is then .apart
  else if announcesStatements is then .statements
  else .part closed

/-- Whether a sentence begins with a display, or with a mark like that of an item, `(i)`, `(a)`. -/
def beginsApart (toks : List PTok) : Bool := match toks with
  | ⟨.begin e, _, _⟩ :: _ => Lex.wDisplayEnvs.contains e
  | ⟨.punct 40, _, _⟩ :: ⟨.word w, _, _⟩ :: ⟨.punct 41, _, _⟩ :: _ => w.length ≤ 4
  | _ => false

/-- Whether a sentence ends with a word that joins the next one to it: `\item $x>1$, or \item $x\le1$.` The second item is an alternative, no statement. -/
def leavesOpen (toks : List PTok) : Bool :=
  (items toks).getLast?.any (·.isIn ph!"or nor not either neither if iff unless when whenever where that assuming provided except until")

/-- The finding for the item behind such an item. -/
def openItemText : Codes :=
  w!"the item in front of this one ends with a word that joins the two ($A$, or): write them in one sentence ($A$ or $B$), or say in front of the list how many of its items hold (At least one of the following holds:)"

/-- The finding for an item that states something behind such a sentence. -/
def unreadFrontText : Codes :=
  w!"the sentence in front of this list is not read, and its words do not say that the items are statements: they may be conditions, or a part of what it says. Change that sentence (The following hold:), or end it with a full stop where it says nothing of the list"

def unreadCasesText : Codes :=
  w!"the sentence in front of this list announces cases, and the item does not say as a condition which case it is about: write the condition (Suppose that $x>1$. Then …), or repeat it in each statement (If $x>1$, then …)"

/-- `in both cases`, `in each of the three cases` at the beginning: how many cases these are (`0`: the words do not say it), and what follows. -/
def allCasesHere (is : Items) : Option (Nat × Items) := do
  let i :: q :: r := is | none
  if i.key != w!"in" then none
  let n ← [(w!"both", 2), (w!"either", 2), (w!"all", 0), (w!"each", 0), (w!"every", 0), (w!"any", 0)].lookup q.key
  let r := (after [ph!"of the", ph!"of these", ph!"of those", ph!"the", ph!"these", ph!"those", ph!"of"] r).getD r
  let (n, r) := match r with
    | k :: r' => match [w!"two", w!"three", w!"four", w!"five", w!"six"].findIdx? (· == k.key) with | some j => (j + 2, r') | none => (n, r)
    | [] => (n, r)
  let c :: r := r | none
  if !c.isIn [w!"case", w!"cases", w!"situation", w!"situations"] || r.head?.any (·.isIn [w!"where", w!"of", w!"in", w!"with", w!"when", w!"that", w!"except", w!"but",
      w!"for", w!"considered"]) then none else some (n, r)

/-- Whether a sentence speaks of all the cases before it, `In both cases, $B$.`, `$B$ in either case.`: how many cases these are (`0`: the words do not say it), and the
sentence without these words. -/
def inAllCases : Items → Option (Nat × Items)
  | [] => none
  | i :: r => match allCasesHere (i :: r) with
    | some (n, r') => some (n, dropComma r')
    | none =>
      -- (`we have, in both cases, that …`)
      match (if i.key == [44] then allCasesHere r else none) with
      | some (n, r') => some (n, if r'.head?.any (·.key == [44]) then dropComma r' else i :: r')
      | none => (inAllCases r).map fun (n, r') => (n, i :: r')

/-- `This is wrong, so $x<1$.`, `Our assumption cannot be true, so $x<1$.` in a proof: the words refute the assumption, `This is a contradiction, so $x<1$.` They are no reason that a
reader may leave out: what follows `so` is said without the assumption. -/
def sayRefuted (is : Items) : Option Items := do
  let links : List (List Codes) := [ph!", so", ph!", and so", ph!", hence", ph!", and hence", ph!", therefore", ph!", and therefore", ph!", thus", ph!", and thus"]
  let i ← (List.range (min is.length 14)).find? fun i => links.any (starts · (is.drop i))
  let a := is.take i
  let a := ((after [ph!"but", ph!"hence", ph!"thus", ph!"therefore", ph!"so", ph!"however", ph!"and", ph!"now", ph!"consequently"] a).map dropComma).getD a
  let its : List (List Codes) := [w!"the", w!"our"].flatMap fun t => [w!"assumption", w!"hypothesis"].map fun n => [t, n]
  let false' : List (List Codes) := [ph!"false", ph!"wrong", ph!"untrue", ph!"incorrect", ph!"not true", ph!"not correct"]
  let ofThis : List (List Codes) := false'.map (w!"is" :: ·) ++ [ph!"is not the case", ph!"cannot be true", ph!"cannot be the case", ph!"cannot be right", ph!"cannot be correct"] ++
    [ph!"is against", ph!"violates"].flatMap fun v => its.map (v ++ ·)
  let ofIt : List (List Codes) := [ph!"is", ph!"was", ph!"must be"].flatMap (fun v => false'.map (v ++ ·)) ++
    [ph!"cannot be true", ph!"cannot be right", ph!"cannot be correct", ph!"cannot hold", ph!"fails", ph!"does not hold", ph!"is violated", ph!"is not satisfied"]
  let says : Bool := (after [ph!"this", ph!"that"] a).any (fun r => ofThis.any fun w => starts w r && r.length == w.length) ||
    (after (ph!"this assumption" :: ph!"this hypothesis" :: its) a).any fun r => ofIt.any fun w => starts w r && r.length == w.length
  if says then some (say (posOf is) ph!"this is a contradiction" ++ is.drop i) else none

/-- `If $y\ge0$, then $x+y>1$, and we have a contradiction.`: one sentence, and so its last part stands under the condition, `If $y\ge0$, then $x+y>1$, a contradiction.` -/
def sayReached (is : Items) : Option Items := do
  let (a, _, r) ← cutLast [ph!", and so", ph!", and", ph!", so", ph!"and"] is
  if !a.any (·.isM) || !has [w!"if", w!"whenever", w!"when", w!"for", w!"implies"] a then none
  let got ← after [ph!"we have", ph!"we get", ph!"we reach", ph!"we obtain", ph!"we arrive at", ph!"we come to", ph!"we are led to", ph!"this is", ph!"that is"] r
  let ends ← after [ph!"a contradiction", ph!"the desired contradiction", ph!"the contradiction"] got
  some (dropCommaEnd a ++ say (posOf r) ph!", a contradiction" ++ ends)

/-- `Both cases give $x^2\ge0$.`, `Combining the two cases gives $x^2\ge0$.`, `The two cases are exhaustive, so $x^2\ge0$.`, `One of the two cases holds, so $x^2\ge0$.`:
`In both cases, $x^2\ge0$.` -/
def sayInCases (is : Items) : Option Items := do
  let gives : List (List Codes) := [ph!"give", ph!"gives", ph!"yield", ph!"yields", ph!"show", ph!"shows", ph!"imply", ph!"implies", ph!"prove", ph!"proves"].flatMap fun v => [v ++ ph!"that", v]
  let group : List (List Codes) := [ph!"the two", ph!"these two", ph!"both", ph!"the", ph!"these", ph!"all", ph!"all the", ph!"all three", ph!"the three", ph!"these three"]
  let i ← (is.take 9).findIdx? (·.isIn [w!"cases"])
  let a := ((after [ph!"hence", ph!"thus", ph!"therefore", ph!"so", ph!"now", ph!"finally"] (is.take i)).map dropComma).getD (is.take i)
  let r := is.drop (i + 1)
  let is' (ws : List (List Codes)) (a : Items) : Bool := ws.any fun w => starts w a && a.length == w.length
  let both : Bool := a.any (·.isIn [w!"both", w!"two"])
  let rest ← if is' [ph!"both", ph!"the two", ph!"all", ph!"all three"] a then
      (after gives r).orElse fun _ => if is' [ph!"the two"] a then after [ph!"are complete , so", ph!"are exhaustive , so"] r else none
    else if is' (group.map (w!"combining" :: ·)) a then after (gives ++ [ph!", we get", ph!", we obtain", ph!", we have", ph!", we see that", ph!", we conclude that"]) r
    else if is' group a then after [ph!"are complete , so", ph!"are exhaustive , so", ph!"exhaust all possibilities , so"] r
    else if is' ([ph!"the two", ph!"these two", ph!"these", ph!"the"].map (ph!"one of" ++ ·)) a then
      after [ph!"holds , so", ph!"must hold , so", ph!"occurs , so", ph!"must occur , so", ph!"applies , so"] r
    else none
  let rest := dropComma rest
  if !startsClause rest then none
  some (say (posOf is) (if both then ph!"in both cases ," else ph!"in all cases ,") ++ rest)

/-- Whether a statement has a condition of its own (`If $B$, then $A$.`), or compares two sets: `Conversely, …` after it is the converse of this statement. -/
def statesCondition (is : Items) : Bool :=
  let arrows : List Codes := [w!"Rightarrow", w!"implies", w!"Longrightarrow", w!"iff", w!"Leftrightarrow", w!"Longleftrightarrow", w!"subseteq", w!"subset", w!"supseteq",
    w!"supset", w!"subsetneq", w!"supsetneq", w!"subsetneqq"]
  has [w!"if", w!"iff", w!"implies", w!"imply", w!"implying", w!"whenever", w!"when", w!"provided", w!"assuming", w!"unless", w!"only", w!"contained", w!"subset",
    w!"equivalent"] is ||
  is.any fun i => match i with
    | .mt ts => ts.any fun t => match t.tok with | .cmd c => arrows.contains c | _ => false
    | _ => false

/-- `$B$, and conversely, if $B$, then $A$.`: a converse in the sentence of a statement that has no condition of its own. -/
def converseInside (is : Items) : Bool :=
  match is.findIdx? (·.isIn [w!"conversely"]) with
  | some k => k ≥ 3 && (is.take k).any (·.isM) && !statesCondition (is.take k) && statesCondition (is.drop k)
  | none => false

/-- `For the converse, suppose that $x>1$.`, `To prove the other inclusion, let $x\in B$.`: `Conversely, …`, also behind a heading. -/
def sayConversely (is : Items) : Option Items := do
  let verbs := [ph!"for the", ph!"in the", ph!"to prove the", ph!"to show the", ph!"to see the", ph!"to establish the", ph!"to verify the"]
  let nouns := [w!"direction", w!"implication", w!"inclusion", w!"inequality"]
  let fronts := verbs.flatMap fun v => ([w!"converse", w!"reverse", w!"opposite", w!"other"].flatMap fun o => nouns.map fun n => v ++ [o, n]) ++ [v ++ [w!"converse"]]
  if !has [w!"converse", w!"reverse", w!"opposite", w!"other"] (is.take 14) then none
  let (a, _, r) ← cut fronts (is.take 14)
  let r := dropComma (r ++ is.drop 14)
  let r := (after [ph!"we"] r).getD r
  if !(a.isEmpty || a.getLast?.any fun i => [[46], [41], [58]].contains i.key) then none
  let i ← r.head?
  if i.isIn [w!"suppose", w!"assume", w!"let", w!"if"] then some (a ++ say i.pos ph!"conversely ," ++ r) else none

/-- A sentence without the words that join it to the text before it. -/
def bareSentence (is : Items) : Items := ((after (joins ++ places) is).map dropComma).getD is

/-- The conditions of a sentence that is made of statements with one each, `If $A$, then $B$.`, `If $A$, then $B$, and if $A'$, then $B'$.`, `For $x>0$, we have $B$.` -/
def conditionsIn (is : Items) : List Items :=
  let next : List (List Codes) := [ph!", and if", ph!"; and if", ph!", while if", ph!", whereas if", ph!", but if", ph!"; if", ph!"and if"]
  let more (r : Items) : Bool := (cut iffWords r).isNone && has [w!"if", w!"when", w!"whenever", w!"provided", w!"unless"] r
  let rec go : Nat → Items → List Items
    | 0, _ => []
    | f + 1, r => match cut [ph!", then", ph!"then"] r with
      | none =>
        -- (`If $x>0$, $x^3>0$.`)
        (match r with
          | .mt ts :: q :: r' => if isStatement ts && q.key == [44] && startsClause r' && !more r' then [[.mt ts]] else []
          | _ => [])
      | some (a, _, b) =>
        if a.isEmpty || has [w!"if"] a then [] else
        match cut next b with
        | some (_, _, r') => (match go f r' with | [] => [] | as => a :: as)
        | none => if more b then [] else [a]
  match bareSentence is with
  | i :: r =>
    if i.key == w!"if" then go 6 r else
    if i.key == w!"for" || i.key == w!"when" then (match r with
      | .mt ts :: q :: r' => if isStatement ts && (q.key == [44] || q.key == w!"we") && !more r' then [[.mt ts]] else []
      | _ => []) else []
  | [] => []

/-- The condition of an assumption, `Suppose first that $A$.`, `Now assume $A$.` -/
def assumedIn (is : Items) : Option Items := do
  let k ← (is.take 8).findIdx? (·.isIn [w!"suppose", w!"assume"])
  if (is.take k).any (·.isM) then none
  let r := (is.drop (k + 1)).dropWhile (·.isIn [w!"first", w!"firstly", w!"now", w!"next", w!"instead", w!"then", w!"finally", w!"secondly", w!"lastly", w!"that"])
  let r := dropPeriod r
  if r.isEmpty || !startsClause r then none else some r

/-- Whether a sentence says when there is equality in an inequality of the sentence before it. -/
def saysEquality (is : Items) : Bool :=
  let is := bareSentence is
  [ph!"equality holds", ph!"the equality holds", ph!"equality occurs", ph!"equality is attained", ph!"we have equality", ph!"there is equality",
    ph!"equality is achieved"].any (starts · is)

/-- Whether a sentence goes on after the cases of a proof: it is no further case, and it states no contradiction. -/
def isAfterCases (is : Items) : Bool :=
  !has [w!"suppose", w!"assume", w!"let", w!"case", w!"cases", w!"consider", w!"remains", w!"otherwise"] (is.take 6) && !has Grammar.wAbsurd is &&
    !(bareSentence is).head?.any (·.isIn [w!"if", w!"for", w!"when", w!"where"])

/-- Whether a sentence is an assumption (`Suppose that …`), and whether it begins another case (`Suppose now that …`). Not one that costs nothing (`We may assume that …`), or that is
added to the assumption before it. -/
def assumptionFront (is : Items) : Option Bool := do
  let k ← (is.take 8).findIdx? (·.isIn [w!"suppose", w!"assume"])
  let front := is.take k
  let idle : List Codes := [w!"now", w!"next", w!"first", w!"firstly", w!"second", w!"secondly", w!"conversely", w!"but", w!"so", w!"then", w!"thus", w!"hence", w!"and", w!"finally",
    w!"instead", w!"on", w!"the", w!"other", w!"hand", w!"contrary", w!"to", w!"for", w!"a", w!"contradiction", w!"we", w!"let", w!"us", w!"therefore", w!"again", w!"lastly", [44]]
  let after := (is.drop (k + 1)).takeWhile fun i => !i.isM && !i.isIn [w!"that"]
  if !front.all (·.isIn idle) || (adding is).isSome || has [w!"further", w!"moreover", w!"also", w!"addition", w!"furthermore", w!"additionally"] after then none
  some (has [w!"now", w!"next", w!"instead", w!"conversely", w!"second", w!"secondly", w!"other"] (front ++ after))

/-- Whether a sentence settles one case and goes on with the others, `For $x>2$ we are done, so $x\le2$.`, `The case $x>2$ is trivial, so $x\le2$.`: what
follows `so` is an assumption. -/
def settledCase (toks : List PTok) : Bool :=
  let is := items (sentenceBody toks)
  let is := ((after (joins ++ places) is).map dropComma).getD is
  let so : List (List Codes) := [ph!"so", ph!"hence", ph!"thus", ph!"therefore", ph!"consequently"]
  match cut (so.map (ph!", and" ++ ·) ++ so.map ([[44]] ++ ·) ++ so.map ([[59]] ++ ·) ++ so.map (ph!"and" ++ ·)) is with
  | some (a, _, b) =>
    -- (the words behind the condition: not `If $x>2$, it is clear that $x^2>4$, so …`)
    let said := (a.reverse.takeWhile (!·.isM)).filterMap fun i => match i with | .wd w _ => some w | _ => none
    (a.head?.any (·.isIn [w!"for", w!"if", w!"when", w!"whenever"]) || starts ph!"the case" a || starts ph!"in the case" a) && has [w!"that"] a == false &&
      said.any [w!"done", w!"finished", w!"settled", w!"trivial", w!"trivially", w!"nothing", w!"clear", w!"obvious", w!"immediate", w!"evident", w!"easy",
        w!"known"].contains &&
      !has [w!"suppose", w!"assume", w!"let", w!"consider"] b && b.any fun i => match i with | .mt ts => isStatement ts | _ => false
  | none => false

/-- The finding about `coprime` and `disjoint` said of three or more objects without `pairwise`. -/
def unclearTogether (toks : List PTok) : Option Unclear :=
  let is := items (sentenceBody toks)
  -- (with `pairwise` before the word)
  let edited : List (List PTok) := [flat (is.flatMap fun i =>
    if i.isIn [w!"coprime", w!"relatively", w!"disjoint"] then say i.pos ph!"pairwise" ++ [i] else [i]) ++ [period (posOf is)]]
  let rec go : Items → Option Codes
    | [] => none
    | i :: rest =>
      let here : Option Codes := do
        if !i.isM then none
        let run := (i :: rest).takeWhile fun x => x.isM || x.isIn [[44], w!"and"]
        let (n, _) ← namedInAll (run.filterMap fun x => match x with | .mt ts => some ts | _ => none)
        if n < 3 then none
        let r ← after [ph!"are", ph!"be"] ((i :: rest).drop run.length)
        let ws := (r.takeWhile fun x => match x with | .wd .. => true | _ => false).map (·.key)
        if ws.any [w!"pairwise", w!"mutually"].contains then none
        if ws.contains w!"coprime" || ws.contains w!"relatively" then
          some w!"`coprime` may be meant of any two of three or more numbers or of all together: write `pairwise coprime`, or $\\gcd(\\gcd(a,b),c)=1$"
        else if ws.contains w!"disjoint" then
          some w!"`disjoint` may be meant of any two of three or more sets or of all together: write `pairwise disjoint`, or $A\\cap B\\cap C=\\emptyset$"
        else none
      here.orElse fun _ => go rest
  (go is).map fun msg => ⟨msg, edited⟩

/-- `there are two distinct integers $a$ and $b$ with …`: `there are distinct integers $a$ and $b$ with …`, where the letters are as many as the number
says. `for every two numbers $x$ and $y$`: `for any two numbers …`. -/
def countStep (is : Items) : Step := (do
  let (a, w, r) ← cut [ph!"there are", ph!"there exist", ph!"for every", ph!"for each"] is
  let .wd v t :: r := r | none
  let n ← numberWords.lookup v
  if w.head? == some w!"for" then
    if n == 2 && (nounsBefore r).isSome && !has [w!"distinct", w!"different"] (r.take 1) then some [a ++ say t.pos ph!"for any two" ++ r] else none
  else
    let r := (after [ph!"pairwise", ph!"mutually"] r).getD r
    let q ← after [ph!"distinct", ph!"different"] r
    let ws ← nounsBefore q
    let (k, _) ← namedInAll (formulaList (q.length + 1) (q.drop ws.length)).1
    if k != n then none
    some [a ++ say t.pos (w ++ ph!"distinct") ++ q] : Option (List Items)).toList

/-- `for any three distinct elements $x$, $y$ and $z$ of $A$`: `for all pairwise distinct elements $x$, $y$ and $z$ of $A$`, where the letters are as many as the word says. -/
def sayAllDistinct (is : Items) : Option Items := do
  let (a, _, r) ← cut [ph!"for any", ph!"for every", ph!"for all", ph!"for each"] is
  let .wd v t :: r := r | none
  let n ← numberWords.lookup v
  if n < 3 then none
  let r := (after [ph!"pairwise", ph!"mutually"] r).getD r
  let q ← after [ph!"distinct", ph!"different"] r
  let ws ← nounsBefore q
  let (k, _) ← namedInAll (formulaList (q.length + 1) (q.drop ws.length)).1
  if k != n then none
  some (a ++ say t.pos ph!"for all pairwise distinct" ++ q)

/-- `There are elements $x$ and $y$ of $A$ with B`, `If there exist distinct divisors $a,b$ of $n$ such that B, …`: `there is an element $x$ of $A$
and an element $y$ of $A$ with B`, an object for each letter; distinct ones `with $x\\neq y$ and B`. `There are distinct $x,y\\in A$ with B`:
`There exist $x,y\\in A$ with $x\\neq y$ and B`. -/
def jointStep (is : Items) : Step := (do
  let (a, _, r) ← cut [ph!"there are", ph!"there exist"] is
  let p := posOf r
  let (dist, r) : Bool × Items := match after [ph!"pairwise distinct", ph!"mutually distinct", ph!"distinct", ph!"pairwise different", ph!"mutually different",
      ph!"different"] r with
    | some r => (true, r)
    | none => (false, r)
  let ns := r.takeWhile fun x => !x.isM
  let stops : List Codes := [w!"no", w!"many", w!"infinitely", w!"finitely", w!"exactly", w!"at", w!"most", w!"least", w!"some", w!"only", w!"always", w!"also", w!"distinct",
    w!"different", w!"disjoint", w!"consecutive", w!"coprime"]
  if ns.any (fun x => match x with
      | .wd w _ => goesOn.contains w || verbWords.contains w || (numberWords.lookup w).isSome || stops.contains w
      | .ot t => t.tok != .punct 45
      | _ => false) then none
  let t (k : Tok) : PTok := ⟨k, p, true⟩
  let ne (x y : List PTok) : List PTok := x ++ [t (.cmd w!"neq")] ++ y
  let differ : List (List PTok) → Option Item
    | [x, y] => some (fm p (ne x y))
    | [x, y, z] => some (fm p (ne x y ++ [t (.cmd w!"land")] ++ ne y z ++ [t (.cmd w!"land")] ++ ne x z))
    | _ => none
  let links : List Codes := [w!"with", w!"satisfying"]
  -- (`with A`, `such that A`: the letters differ and A)
  let apart (ls : List (List PTok)) (tail : Items) : Option Items := do
    if !dist then some tail else
    let d ← differ ls
    match tail with
    | .wd w q :: .mt m :: r' => if links.contains w then some (.wd w q :: d :: say p ph!"and" ++ .mt m :: r') else some (say p ph!"with" ++ d :: tail)
    | .wd w q :: .wd w' q' :: r' =>
      if w == w!"such" && w' == w!"that" && !r'.isEmpty then some (.wd w q :: .wd w' q' :: d :: say p ph!"and" ++ r')
      else if links.contains w then none else some (say p ph!"with" ++ d :: tail)
    | _ => some (say p ph!"with" ++ d :: tail)
  let commas (ts : List PTok) : List (List PTok) :=
    let rec go : Nat → List PTok → List (List PTok)
      | 0, l => [l]
      | f + 1, l => match splitTop (· == .msym 44) l with
        | some (x, _, r) => x :: go f r
        | none => [l]
    go ts.length ts
  -- the letters, in one formula or in several
  let rec letters : Nat → Items → List (List PTok) → List (List PTok) × Items
    | f + 1, .mt x :: rest, acc =>
      let acc := acc ++ commas (bodyOf x)
      match rest with
      | .ot c :: .wd w q :: .mt y :: r' => if c.tok == .punct 44 && w == w!"and" then (acc ++ commas (bodyOf y), r') else (acc, .ot c :: .wd w q :: .mt y :: r')
      | .ot c :: .mt y :: r' => if c.tok == .punct 44 then letters f (.mt y :: r') acc else (acc, .ot c :: .mt y :: r')
      | .wd w q :: .mt y :: r' => if w == w!"and" then (acc ++ commas (bodyOf y), r') else (acc, .wd w q :: .mt y :: r')
      | r' => (acc, r')
    | _, r, acc => (acc, r)
  if ns.isEmpty then do
    let .mt x :: tail := r | none
    let (l, rel, _) ← splitTop isRelTok (bodyOf x)
    let ls := commas l
    if rel.tok != .cmd w!"in" || ls.length < 2 || !(ls.all fun x => (single (formulaOf 0 x)).isSome) || (!dist && starts ph!"there exist" (is.drop a.length)) then none
    some [a ++ say p ph!"there exist" ++ .mt x :: (← apart ls tail)]
  else do
    let (ls, tail) := letters (r.length + 1) (r.drop ns.length) []
    if ls.length < 2 || ls.length > 3 || !(ls.all fun x => (single (formulaOf 0 x)).isSome) then none
    -- (the object of the noun, `of $A$`: without one, the phrase is read as it is)
    let comp := tail.takeWhile fun x => match x with | .wd w _ => ![w!"with", w!"such", w!"satisfying", w!"where", w!"which", w!"that", w!"whose", w!"for", w!"if", w!"then", w!"and", w!"or", w!"so"].contains w | .mt _ => true | _ => false
    if !comp.head?.any (·.isIn [w!"of", w!"in", w!"on", w!"over", w!"from"]) || comp.any (fun x => x.isIn verbWords) || !(comp.any (·.isM)) then none
    let one ← singularNP ns
    let objects := ls.map fun x => one ++ fm p x :: comp
    let joined := ((objects.drop 1).foldl (fun (acc : Items) o => acc ++ say p ph!"and" ++ o) (objects.headD []))
    some [a ++ say p ph!"there is" ++ joined ++ (← apart ls (tail.drop comp.length))] : Option (List Items)).toList

/-! ### Different objects -/

/-- A formula that stands for one value: no statement, no signature, no list and no sequence. -/
def oneValue (ts : List PTok) : Bool :=
  !isStatement ts && !isSignature ts && !(bodyOf ts).isEmpty && (splitTop (· == .msym 44) (bodyOf ts)).isNone && (sequenceLetter ts).isNone

/-- Whether a clause may begin with its subject after the pieces `acc` (the last one first); a list of three objects goes on there. -/
def opensClause (acc : Items) : Bool := acc.isEmpty ||
  (acc.head?.any (·.isIn [[44], w!"that", w!"then", w!"if", w!"and", w!"or", w!"but", w!"whenever", w!"when", w!"unless", w!"have", w!"with", w!"where",
    w!"suppose", w!"assume"]) && !(acc.head?.any (·.isIn [[44], w!"and"]) && (acc[1]?).any (·.isM)))

/-- Whether a clause may end before the pieces `r`. -/
def endsClause (r : Items) : Bool := r.isEmpty || r.head?.any (·.isIn [[44], [59], w!"and", w!"or", w!"but", w!"if", w!"iff", w!"then", w!"for", w!"whenever",
  w!"when", w!"unless", w!"implies", w!"only", w!"provided"])

/-- `$A$ is disjoint from $B$`, `$A$ and $B$ do not intersect`, `$A\cup C$ and $B$ are disjoint`: `$A\cap B=\emptyset$`. `$A$ intersects $B$`,
`$A$ and $B$ are not disjoint`, `$A$ and $B$ have nonempty intersection`: `$A\cap B\neq\emptyset$`. -/
def disjointStep (is : Items) : Step :=
  let p := posOf is
  let t (k : Tok) : PTok := ⟨k, p, true⟩
  let side (x : List PTok) : List PTok :=
    let b := bodyOf x
    if (withTop 0 b).any fun (k, top) => top && [Tok.cmd w!"cup", .cmd w!"cap", .cmd w!"setminus", .cmd w!"backslash", .cmd w!"times", .cmd w!"triangle",
      .msym 43, .msym 45].contains k.tok then [t (.msym 40)] ++ b ++ [t (.msym 41)] else b
  let meet (apart : Bool) (x y : List PTok) : Item :=
    fm p (side x ++ [t (.cmd w!"cap")] ++ side y ++ [t (if apart then .msym 61 else .cmd w!"neq"), t (.cmd w!"emptyset")])
  -- (which of the phrases follows, and whether it says that nothing is common)
  let says (ps : List (List Codes × Bool)) (r : Items) : Option (Bool × Items) := ps.findSome? fun (q, apart) => (after [q] r).map (apart, ·)
  let one : List (List Codes × Bool) := [(ph!"is disjoint from", true), (ph!"is disjoint to", true), (ph!"does not intersect", true),
    (ph!"is not disjoint from", false), (ph!"intersects", false)]
  let two : List (List Codes × Bool) := [(ph!"are disjoint", true), (ph!"do not intersect", true), (ph!"have empty intersection", true),
    (ph!"have an empty intersection", true), (ph!"are not disjoint", false), (ph!"intersect", false), (ph!"have nonempty intersection", false),
    (ph!"have a nonempty intersection", false), (ph!"have non-empty intersection", false), (ph!"have a non-empty intersection", false)]
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := do
        let .mt x := i | none
        if !oneValue x || !opensClause acc then none
        let one := one ++ (if acc.head?.any (·.isIn [w!"with"]) then [(ph!"disjoint from", true)] else [])
        match says one rest, rest with
        | some (apart, .mt y :: r), _ => if oneValue y && endsClause r then some (acc.reverse ++ meet apart x y :: r) else none
        | some _, _ => none
        | none, .wd a _ :: .mt y :: r =>
          if a != w!"and" || !oneValue y then none
          let (apart, r) ← says two r
          if endsClause r then some (acc.reverse ++ meet apart x y :: r) else none
        | _, _ => none
      match here with
      | some r => some r
      | none => go (i :: acc) rest
  (go [] is).toList.map ([·])

/-- `$x$ is different from $y$`, `$x$ does not equal $y$`, `$f(a)$ and $f(b)$ are not equal`, `$x$ and $y$ differ`: `$x\neq y$`. `two different points`,
`Let $x$ and $y$ be different points.`: `distinct`. Of three objects, `different` leaves open whether every two of them are. -/
def differentStep (is : Items) : Step :=
  let p := posOf is
  let ne (x y : List PTok) : Item := fm p (bodyOf x ++ [⟨.cmd w!"neq", p, true⟩] ++ bodyOf y)
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := do
        let .mt x := i | none
        if !oneValue x || !opensClause acc then none
        let froms := [ph!"is different from", ph!"is distinct from", ph!"is not equal to", ph!"is unequal to", ph!"does not equal", ph!"differs from"] ++
          (if acc.head?.any (·.isIn [w!"with"]) then [ph!"different from", ph!"distinct from"] else [])
        match after froms rest with
        | some (.mt y :: r) => if oneValue y && endsClause r then some (acc.reverse ++ ne x y :: r) else none
        | some _ => none
        | none => match rest with
          | .wd a _ :: .mt y :: r =>
            if a != w!"and" || !oneValue y then none
            let r ← after [ph!"are different from each other", ph!"are different", ph!"are distinct", ph!"are not equal", ph!"are unequal", ph!"differ"] r
            if endsClause r then some (acc.reverse ++ ne x y :: r) else none
          | _ => none
      match here with
      | some r => some r
      | none => go (i :: acc) rest
  let rec noun : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      if i.isIn [w!"different"] && acc.head?.any (·.isIn [w!"two", w!"three", w!"be", w!"are", w!"any", w!"all", w!"pairwise", w!"mutually", w!"of"]) &&
          rest.head?.any (fun x => match x with | .wd w _ => !goesOn.contains w | _ => false) then some (acc.reverse ++ say i.pos ph!"distinct" ++ rest)
      else if i.isIn [w!"different"] && acc.head?.any (·.isIn [w!"be"]) && rest.isEmpty then some (acc.reverse ++ say i.pos ph!"distinct")
      else noun (i :: acc) rest
  (go [] is).toList.map ([·]) ++ (noun [] is).toList.map ([·])

/-- `Let $x\neq y\in A$.`, `for all $x\neq y$ in $A$`: `Let $x,y\in A$ with $x\neq y$.`; `Let $x\neq y$ be real numbers.`: `Let $x$ and $y$ be distinct
real numbers.` For two new letters. -/
def unequalPair (c : Ctx) (is : Items) : Step :=
  let binds : List Codes := [w!"let", w!"all", w!"every", w!"each", w!"any", w!"for", w!"fix", w!"given", w!"take", w!"consider"]
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := do
        let .mt ts := i | none
        if !acc.head?.any (·.isIn binds) then none
        let (x, e, r) ← splitTop (fun t => t == .cmd w!"ne" || t == .cmd w!"neq") (bodyOf ts)
        let (y, dom) : List PTok × Option (List PTok) := match splitTop (· == .cmd w!"in") r with | some (y, _, d) => (y, some d) | none => (r, none)
        let vx ← single (formulaOf 0 x)
        let vy ← single (formulaOf 0 y)
        if vx == vy || c.avoid.contains vx || c.avoid.contains vy then none
        let p := i.pos
        let pair (d : List PTok) (r : Items) : Items := acc.reverse ++ fm p (x ++ [⟨.msym 44, p, true⟩] ++ y ++ [⟨.cmd w!"in", p, true⟩] ++ d) ::
          say p ph!"with" ++ [fm p (x ++ [e] ++ y)] ++ (match after [ph!"with"] r with | some r' => say p ph!"and" ++ r' | none => r)
        match dom, rest with
        | some d, _ => if (relsOf (formulaOf 0 d)).isEmpty then some (pair d rest) else none
        | none, .wd w t :: r =>
          if w == w!"in" then
            let .mt d :: r := r | none
            if isStatement d then none else some (pair (bodyOf d) r)
          else if w == w!"be" then
            let r := (after [ph!"two distinct", ph!"distinct", ph!"two"] r).getD r
            let .wd n _ :: _ := r | none
            if [w!"a", w!"an", w!"the", w!"such", w!"as"].contains n || goesOn.contains n then none
            some (acc.reverse ++ [fm p x] ++ say p ph!"and" ++ [fm p y, .wd w t] ++ say p ph!"distinct" ++ r)
          else none
        | _, _ => none
      match here with
      | some r => some r
      | none => go (i :: acc) rest
  (go [] is).toList.map ([·])

/-- `Let $a<b<c$.`, `Let $0<a\le b\le c$.`, a chain with three or more new letters: `Let $a$, $b$ and $c$ be real numbers with $a<b<c$.` Of index
letters (`Let $i<j<k$.`) the text has to say what they are, and beside a type of the article of the others too. -/
def orderStep (c : Ctx) (is : Items) : Step := (do
  let [.wd l _, .mt ts] := is | none
  let rs := relsOf ts
  if c.types || l != w!"let" || rs.length < 2 || !rs.all isBound then none
  let news := (chainTerms (rs.length + 1) (bodyOf ts)).filterMap fun x => (single (formulaOf 0 x)).bind fun v =>
    if c.avoid.contains v then none else some (x, v)
  let vs := news.map (·.2)
  if vs.length < 3 || vs.eraseDups.length != vs.length || vs.any Math.isIndexLetter || (new c ts).any (!vs.contains ·) then none
  let p := posOf is
  some [say p ph!"let" ++ subjectOf p (news.map (·.1)) ++ say p ph!"be real numbers with" ++ [.mt ts]] : Option (List Items)).toList

/-- The clauses of a condition with the subject of each as letters: `$x\in A$ is P` says `$x\in A$` and `$x$ is P`, and `$x\in A$ and $y\in B$ are P`,
`$x,y\in A$ are P` say it of both. `The integer $a>m$ is P` says `$a>m$` and `the integer $a$ is P`. A new letter at the other end of a bound (not `known`) is one of the numbers too, `b` of
`$a<b$ and $c>0$ are integers`; whether `$a<b$ and $c>0$ are even` says it of `b`, the words leave open. -/
def splitSubjects (known : Codes → Bool) (is : Items) : Option Items :=
  let verbs : List Codes := [w!"is", w!"are"]
  let constants : List Codes := [w!"\\pi", w!"\\infty", w!"e"]
  let ends (d : List PTok) : List (List PTok) := (chainTerms (d.length + 1) d).filter fun x => (single (formulaOf 0 x)).any fun v => !known v && !constants.contains v
  let numbers (r : Items) : Bool := (r.takeWhile fun x => match x with | .wd w _ => ![w!"with", w!"such", w!"satisfying", w!"and", w!"or"].contains w | _ => false).getLast?.any
    (·.isIn [w!"integers", w!"numbers", w!"primes", w!"rationals", w!"naturals", w!"reals", w!"irrationals"])
  let rec go : Nat → Items → Items → Bool → Items × Bool
    | 0, is, acc, ch => (acc.reverse ++ is, ch)
    | _ + 1, [], acc, ch => (acc.reverse, ch)
    | f + 1, i :: r, acc, ch => match i with
      | .mt ts =>
        -- (the formulas of one subject)
        let run := r.takeWhile fun x => x.isM || x.key == [44] || x.key == w!"and"
        let objs := ts :: run.filterMap fun x => match x with | .mt t => some t | _ => none
        let v := r.drop run.length
        let said := objs.map introOf
        (match v with
        | .wd v0 _ :: _ =>
          if verbs.contains v0 && (v0 == w!"are" || run.isEmpty) && (run.isEmpty || run.getLast?.any (·.isM)) && said.all (·.isSome) &&
              subjectStarts (v0 == w!"is") acc.reverse then
            let ns := said.flatMap fun o => match o with | some (ns, _, _) => ns | none => []
            if (v0 == w!"are") != (ns.length ≥ 2) then go f r (i :: acc) ch else
            let more := v0 == w!"are" && said.any fun o => match o with | some (_, 3, d) => !(ends d).isEmpty | _ => false
            if more && !numbers (v.drop 1) then go f r (i :: acc) ch else
            let ns := if !more then ns else said.flatMap fun o => match o with | some (ns, k, d) => ns ++ (if k == 3 then ends d else []) | none => []
            -- (`and` between the conditions)
            let front := (objs.map fun t => [Item.mt t]).intersperse (say i.pos ph!"and")
            -- (`the integer $a>m$ is even`: the noun goes with the letter)
            let (noun, acc) : Items × Items := match acc with
              | n :: t :: before => if v0 == w!"is" && n.isIn [w!"integer"] && t.isIn [w!"the"] then ([t, n], before) else ([], acc)
              | _ => ([], acc)
            go f v ((front.flatten ++ say i.pos ph!"and" ++ noun ++ subjectOf i.pos ns).reverse ++ acc) true
          else go f r (i :: acc) ch
        | _ => go f r (i :: acc) ch)
      | _ => go f r (i :: acc) ch
  match go (is.length + 1) is [] false with
  | (r, true) => some r
  | _ => none

/-- `If $U\subseteq X$ is open and $V\subseteq X$ is open, then …`, `Suppose that $x,y\in G$ are central.`, `$A$ if $x\in B$ is …`: the condition with
its subjects as letters (`splitSubjects`). -/
def subjectStep (c : Ctx) (is : Items) : Step :=
  let splitSubjects := splitSubjects fun v => c.avoid.contains v || c.given.contains v
  let one (o : Option Items) : Step := match o with | some r => [[r]] | none => []
  match after [ph!"suppose that", ph!"assume that", ph!"we assume that", ph!"suppose", ph!"assume"] is with
  | some r => one ((splitSubjects r).map (say (posOf is) ph!"suppose that" ++ ·))
  | none =>
    match is.findIdx? (·.isIn [w!"if", w!"whenever", w!"when"]) with
    | none => []
    | some k =>
      let r := is.drop (k + 1)
      let e := (r.findIdx? (·.key == w!"then")).getD r.length
      -- (without `then`: up to the comma after which a clause starts)
      let e := if e < r.length then e else ((List.range r.length).find? fun i => (r[i]?).any (·.key == [44]) && startsClause (r.drop (i + 1))).getD r.length
      one ((splitSubjects (r.take e)).map fun x => is.take (k + 1) ++ x ++ r.drop e)

/-- `for every open set $U\subseteq X$`, `for all $A,B\subseteq X$`, `there is a finite set $A\subseteq X$ with …`: the subsets by their noun, `for every
open subset $U$ of $X$`. -/
def subsetStep (is : Items) : Step :=
  let quantifiersOf : List Codes := [w!"every", w!"each", w!"any", w!"all", w!"some", w!"no", w!"two", w!"exists", w!"exist", w!"is"]
  let rec go : Nat → Items → Items → Bool → Items × Bool
    | 0, is, acc, ch => (acc.reverse ++ is, ch)
    | _ + 1, [], acc, ch => (acc.reverse, ch)
    | f + 1, i :: r, acc, ch => match i with
      | .mt ts => (match introOf ts, acc with
        | some (ns, 2, d), .wd w q :: acc' =>
          let proper : Bool := (relsOf ts).contains (.cmd w!"subsetneq")
          let noun : Bool := [w!"set", w!"sets", w!"subset", w!"subsets"].contains w
          let there : Bool := (w == w!"is" || w == w!"exists" || w == w!"exist") && acc'.head?.any (·.key == w!"there")
          if proper || hasTopRel d || !(noun || (quantifiersOf.contains w && (w != w!"is" || there) && (![w!"exists", w!"exist"].contains w || there))) then go f r (i :: acc) ch else
          -- (`For every set $A\subseteq\mathbb{R}$ and $B$ we have …`: the noun may be meant of `B` too, `Grammar.nounBefore`)
          let alone : Bool := [w!"set", w!"subset"].contains w && match r, ns.getLast?.bind letterAt with
            | .wd a _ :: .mt t :: _, some (v, []) => a == w!"and" && (single t).any (Grammar.besideLetters v)
            | _, _ => false
          if alone then go f r (i :: acc) ch else
          let many : Bool := ns.length ≥ 2 || [w!"sets", w!"subsets"].contains w || w == w!"all" || w == w!"two"
          let name : Items := say i.pos [if many then w!"subsets" else w!"subset"]
          let list := (ns.intersperse [⟨.msym 44, i.pos, true⟩]).flatten
          let new : Items := (if noun then [] else [.wd w q] ++ (if there then say i.pos ph!"a" else [])) ++ name ++ [fm i.pos list] ++ say i.pos ph!"of" ++ [fm i.pos d]
          go f r (new.reverse ++ acc') true
        | _, _ => go f r (i :: acc) ch)
      | _ => go f r (i :: acc) ch
  match go (is.length + 1) is [] false with
  | (r, true) => [[r]]
  | _ => []

/-- `A if and only if B for every NP`: `A if and only if for every NP, B`, where `A` does not name what the phrase binds. If it
does, the phrase is about both sides: `For every NP, A if and only if B`. -/
def iffBinder (c : Ctx) (pre b : Items) : Step := (do
  let (p, w, q) ← cut iffWords b
  if (cut iffWords q).isSome || !startsClause p then none
  let q ← binderFirst c none q
  let (_, _, r) ← cutLast [ph!"for all", ph!"for every", ph!"for each", ph!"for any", ph!"for"] b
  let ls := newLetters c r
  if ls.isEmpty then none
  if !(lettersIn p).any ls.contains then some [pre ++ p ++ say (posOf q) w ++ q] else
  let i ← q.findIdx? (·.key == [44])
  some [pre ++ q.take (i + 1) ++ p.map tidy ++ say (posOf q) w ++ q.drop (i + 1)] : Option (List Items)).toList

/-- `every shortest path in $G$ from $u$ to $w$ contains an edge of $M$`: `for every shortest path $P$ in $G$ from $u$ to $w$ there is an
edge $e$ of $P$ with $e\in M$`; `$P$ contains a vertex of $S$`: `there is a vertex $e$ of $P$ with $e\in S$`. -/
def containsStep (c : Ctx) (is : Items) : Step := (do
  let k ← (List.range is.length).find? fun k => (is[k]?).any (·.isIn [w!"contains", w!"contain"]) && (is[k + 1]?).any (·.isIn [w!"a", w!"an", w!"some"]) &&
    (is[k + 2]?).any (·.isIn [w!"edge", w!"vertex"]) && (is[k + 3]?).any (·.isIn [w!"of", w!"in", w!"from"]) && (is[k + 4]?).any (·.isM)
  let .mt set ← is[k + 4]? | none
  let noun ← is[k + 2]?
  let p := posOf is
  let rest := is.drop (k + 5)
  if isStatement set || !(rest.isEmpty || rest.head?.any (·.isIn [[44], [59], w!"and", w!"for", w!"if", w!"whenever"])) then none
  let before := is.take k
  let used := c.avoid ++ lettersIn is
  let free (ls : List Nat) : Option Nat := ls.find? fun l => !used.contains [l]
  let e ← free [101, 102, 103, 104, 120, 121, 122]
  let there (of : Item) : Items := say p [w!"there", w!"is", if noun.key == w!"edge" then w!"an" else w!"a", noun.key] ++ [fm p [⟨.mvar e, p, true⟩]] ++ say p ph!"of" ++ [of] ++
    say p ph!"with" ++ [fm p ([⟨.mvar e, p, true⟩, ⟨.cmd w!"in", p, true⟩] ++ bodyOf set)]
  match before.getLast? with
  | none => none
  | some (.mt x) =>
    -- (the subject is a letter: not the last one of a noun phrase)
    let s := before.dropLast
    if (single x).isSome && (s.isEmpty || s.getLast?.any (·.isIn [[44], w!"then", w!"that", w!"and", w!"if", w!"only", w!"or"])) && !s.getLast?.any (·.key == w!"and" && s.length > 1 && (s[s.length - 2]?).any (·.isM)) then
      some [s ++ there (.mt x) ++ rest]
    else every before there rest free p
  | _ => every before there rest free p : Option (List Items)).toList
where
  every (before : Items) (there : Item → Items) (rest : Items) (free : List Nat → Option Nat) (p : Nat) : Option (List Items) := do
    let i ← (List.range before.length).reverse.find? fun i => (before[i]?).any (·.isIn [w!"every", w!"each", w!"any"]) &&
      !(i ≥ 1 && (before[i - 1]?).any (·.key == w!"for"))
    let np := before.drop (i + 1)
    let j ← np.findIdx? (·.isIn [w!"path", w!"walk", w!"trail", w!"cycle", w!"circuit"])
    if has [[44], w!"and", w!"or", w!"is", w!"such", w!"with"] np then none
    let (x, np') ← match np[j + 1]? with
      | some (.mt x) => if (single x).isSome then some (Item.mt x, np) else none
      | _ => do
        let l ← free [80, 81, 82, 87, 67]
        let x := fm p [⟨.mvar l, p, true⟩]
        some (x, np.take (j + 1) ++ [x] ++ np.drop (j + 1))
    some [before.take i ++ say p ph!"for every" ++ np' ++ there x ++ rest]

/-- `a $u$--$w$ path in $G$`: `a path in $G$ from $u$ to $w$` (also a walk or a trail, also with one hyphen). -/
def betweenStep (is : Items) : Step :=
  let hy (i : Item) : Bool := i.key == [45]
  let kinds := [w!"path", w!"paths", w!"walk", w!"walks", w!"trail", w!"trails"]
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := match i, rest with
        | .mt u, h :: r =>
          if !hy h || isStatement u then none else
          let r := match r with | h' :: r' => if hy h' then r' else r | [] => []
          match r with
          | .mt w :: k :: r =>
            if isStatement w || !k.isIn kinds then none else
            let p := k.pos
            let ends := say p ph!"from" ++ [.mt u] ++ say p ph!"to" ++ [.mt w]
            match r with
            | .wd o t :: .mt g :: r' => if o == w!"in" && !isStatement g then some (acc.reverse ++ [k, .wd o t, .mt g] ++ ends ++ r') else some (acc.reverse ++ [k] ++ ends ++ r)
            | _ => some (acc.reverse ++ [k] ++ ends ++ r)
          | _ => none
        | _, _ => none
      match here with
      | some r => some r
      | none => go (i :: acc) rest
  match go [] is with
  | some r => [[r]]
  | none => []

/-- The words before a convention that say how long it holds (`Throughout this paper,`, `From now on,`), and the rest. -/
def scopeWords (is : Items) : Items × Items :=
  let lead := is.takeWhile fun i => match i with
    | .wd w _ => ![w!"let", w!"we", w!"fix", w!"consider", w!"a", w!"an"].contains w
    | .ot t => t.tok == .punct 44
    | .mt _ => false
  if lead.length ≤ 9 && lead.head?.any (·.isIn [w!"throughout", w!"henceforth", w!"in", w!"from", w!"for"]) then (lead, is.drop lead.length) else ([], is)

/-- `Let $G=(V,E)$ be a finite simple graph.`: `Let $V$ be a finite set, let $G$ be a simple graph on $V$, and let
$E$ be the edge set of $G$.` (with adjectives of the graph, `connected`; `undirected` says nothing beside
`simple`), also with further statements `, let $T\subseteq V$`. The same for `Throughout, let …`, `Throughout, $G=(V,E)$ denotes a finite
simple graph.` and `Fix|Consider a finite simple graph $G=(V,E)$.` For a vocabulary in which a graph is one on a set of vertices. -/
def graphStep (is : Items) : Step := (do
  let (lead, r) := scopeWords is
  let r := (after [ph!"we"] r).getD r
  -- the words of the graph, up to `graph`
  let words (r : Items) : Items × Items :=
    let np := r.takeWhile fun x => match x with | .wd w _ => w != w!"graph" | .ot t => t.tok == .punct 44 | .mt _ => false
    (np, r.drop np.length)
  let (ts, np, rest) ←
    (do let r ← after [ph!"let"] r
        match r with
        | .mt ts :: r =>
          let (np, r) := words (← after [ph!"be a", ph!"be an"] r)
          some (ts, np, ← after [ph!"graph"] r)
        | _ => none) <|>
    (do if lead.isEmpty then none
        match r with
        | .mt ts :: r =>
          let (np, r) := words (← after [ph!"is a", ph!"is an", ph!"denotes a", ph!"denotes an", ph!"will denote a", ph!"will denote an",
            ph!"always denotes a", ph!"will always denote a", ph!"will be a", ph!"stands for a"] r)
          some (ts, np, ← after [ph!"graph"] r)
        | _ => none) <|>
    (do let (np, r) := words (← after [ph!"fix a", ph!"fix an", ph!"consider a", ph!"consider an", ph!"let a", ph!"let an"] r)
        match ← after [ph!"graph"] r with
        | .mt ts :: r => some (ts, np, (after [ph!"be given"] r).getD r)
        | _ => none)
  if !(rest.isEmpty || (after [ph!"and let", [[44], w!"let"], [[44], w!"and", w!"let"]] rest).isSome) then none
  let ws := np.map (·.key)
  if !ws.contains w!"simple" || np.any (fun x => match x with | .wd w _ => w != w!"and" && goesOn.contains w | _ => false) then none
  let (g, e, v) ← splitTop (· == .msym 61) (bodyOf ts)
  if e.tok != .msym 61 then none
  let inside ← match v.head?, v.getLast? with
    | some o, some z => if o.tok == .msym 40 && z.tok == .msym 41 then some (v.drop 1).dropLast else none
    | _, _ => none
  let (vs, _, es) ← splitTop (· == .msym 44) inside
  let one (x : List PTok) : Bool := (singles (formulaOf 0 x)).any (·.length == 1)
  if !one g || !one vs || !one es then none
  let p := posOf r
  let adjs := (np.filter fun x => !x.isIn [w!"finite", w!"undirected", w!"simple", w!"and", [44]]) ++ say p ph!"simple"
  let vowel := adjs.head?.any fun x => match x.key with | k :: _ => [97, 101, 105, 111, 117].contains k | [] => false
  some [lead ++ say p ph!"let" ++ [fm p vs] ++ say p (if ws.contains w!"finite" then ph!"be a finite set" else ph!"be a set") ++ say p ph!", let" ++ [fm p g] ++
    say p [w!"be", if vowel then w!"an" else w!"a"] ++ adjs ++ say p ph!"graph on" ++ [fm p vs] ++ say p ph!", and let" ++ [fm p es] ++
    say p ph!"be the edge set of" ++ [fm p g] ++ rest] : Option (List Items)).toList

/-! ### Indices and the terms of a list -/

/-- `$i=1,\dots,n$` after `for`: `$i\in\{1,\dots,n\}$`. -/
def rangeFormula (ts : List PTok) : Option Item := do
  let (l, _, r) ← splitTop (· == .msym 61) (bodyOf ts)
  let _ ← singles (formulaOf 0 l)
  if (splitTop (· == .msym 44) r).isNone || hasTopRel r then none
  let p := posOf [.mt ts]
  let t (k : Tok) : PTok := ⟨k, p, true⟩
  some (fm p (l ++ [t (.cmd w!"in"), t (.csym 123)] ++ r ++ [t (.csym 125)]))

/-- `$i\neq j$`, `$i<j$`, `$1\le i<j\le n$` with two letters that nothing binds: the letters, and whether the formula gives
their first and last value. -/
def pairFormula (bound : List Codes) (ts : List PTok) : Option (PTok × PTok × Bool) := do
  let rs := relsOf ts
  let ne := match rs with | [r] => [Tok.cmd w!"ne", .cmd w!"neq"].contains r | _ => false
  if rs.isEmpty || !(ne || rs.all isLe || rs.all (· == .msym 60) || rs.all fun r => isLe r || r == .msym 60) then none
  let terms := chainTerms (rs.length + 1) (bodyOf ts)
  let news := terms.filterMap fun x => match x with
    | [t] => if (single (formulaOf 0 x)).any (!bound.contains ·) then some t else none
    | _ => none
  match news with
  | [a, b] =>
    if a.tok == b.tok || (letters ts).any (fun l => !bound.contains l && l != symKey a && l != symKey b) then none
    let ends := (terms.head?.any (· != [a])) && (terms.getLast?.any (· != [b]))
    some (a, b, ends)
  | _ => none

/-- The letters of `$x<y$`, `$0<x<y$`, `$x_1\ne x_2$` and `$x<y<z$`, where nothing else binds them, and whether the formula gives their first and last value.
`plural`: also those of `$x>y$` and `$0<x<y$`. Not those of `$1\le i\le n$` and `$1\le i<j\le n$` where nothing says what `n` is: this `n` is meant as a known number. -/
def chainLetters (bound : List Codes) (plural : Bool) (ts : List PTok) : Option (List (List PTok) × Bool) := do
  let rs := relsOf ts
  let ne := match rs with | [r] => [Tok.cmd w!"ne", .cmd w!"neq"].contains r | _ => false
  if rs.isEmpty || !(ne || rs.all (fun r => isLe r || r == .msym 60) || (plural && rs.all fun r => isGe r || r == .msym 62)) then none
  let terms := chainTerms (rs.length + 1) (bodyOf ts)
  let named (x : List PTok) : Option Codes := match single (formulaOf 0 x), x with
    | some v, _ => some v
    | none, [_, u, n] => if u.tok == .msym 95 && (match n.tok with | .mnum _ => true | _ => false) then (letters (formulaOf 0 x)).head? else none
    | _, _ => none
  let news := terms.filter fun x => (named x).any (!bound.contains ·)
  let keys := news.filterMap named
  if news.length < 2 || news.length > 4 || (news.map fun x => x.map (·.tok)).eraseDups.length != news.length || (letters ts).any (fun l => !bound.contains l && !keys.contains l) then none
  let isNew (x : List PTok) : Bool := (named x).any (!bound.contains ·)
  let first := terms.head?.any isNew
  let last := terms.getLast?.any isNew
  if !first && last && !(plural && news.length == 2 && rs.getLast? == some (.msym 60)) then none
  some (news, !first && !last)

/-- `there are $x<y$ with $φ$`, `for some $x<y<z$`: `there are $x$ and $y$ with $x<y$ such that $φ$`, `for some $x,y,z$ with $x<y<z$`. The words introduce all letters of the
formula that nothing else binds. Not `for some $y>x$`, `there is $x<y$`: there `y` or `x` is a number from before. `unread`: letters of sentences that are not read. -/
def allNamed (bound unread : List Codes) (is : Items) : Option Items := do
  let p := posOf is
  let there := starts ph!"there" is
  let q ← [ph!"there are some", ph!"there exist some", ph!"there are", ph!"there exist", ph!"for some"].find? (starts · is)
  let .mt ts :: more := is.drop q.length | none
  let (news, ends) ← chainLetters bound there ts
  if !ends && news.any (fun x => (letters (formulaOf p x)).any unread.contains) then none
  let index := news.all fun x => (letters (formulaOf p x)).all Math.isIndexLetter
  let ints := ends && index
  -- (`for some $x_1<x_2$`: `for some real numbers $x_1<x_2$`)
  if !there && news.any (·.length > 1) then
    return say p ph!"for some" ++ say p (if index then ph!"integers" else ph!"real numbers") ++ [.mt ts] ++ more
  let more ← if there then (after [ph!"such that", ph!"with", ph!"satisfying", ph!"for which"] more).map (say p ph!"such that" ++ ·) else some more
  let names : Items := match news with
    | [a, b] => [fm p a] ++ say p ph!"and" ++ [fm p b]
    | xs => if there then xs.dropLast.flatMap (fun x => fm p x :: say p [[44]]) ++ say p ph!"and" ++ (xs.getLast?.toList.map (fm p ·))
      else [fm p ((xs.intersperse [⟨.msym 44, p, true⟩]).flatten)]
  some (say p (if there then ph!"there are" else ph!"for some") ++ (if ints then say p ph!"integers" else []) ++ names ++ say p ph!"with" ++ [.mt ts] ++ more)

/-- The finding about `$f(x_1)=f(x_2)$ for some $x_1<x_2$`, where `f` is a function on a smaller set than the line (`onPart`): `allNamed` reads the two letters as real numbers, and the
words do not say that these lie in the set. -/
def someOutside (bound : List Codes) (onPart : Codes → Bool) (toks : List PTok) : Option Codes :=
  let is := items (Flex.sentenceBody toks)
  (List.range is.length).findSome? fun k => do
    if !starts ph!"for some" (is.drop k) then none
    let some (.mt ts) := is[k + 2]? | none
    let (news, _) ← chainLetters bound false ts
    if !news.any (·.length > 1) then none
    let names := news.flatMap fun x => letters (formulaOf 0 x)
    let f ← is.findSome? fun i => match i with
      | .mt us => (letters us).find? fun g => onPart g && (argumentsOf [g] us).any names.contains
      | _ => none
    some (w!"$" ++ f ++ w!"$ is defined on a smaller set than the line, and the words `for some` do not say that the numbers behind them lie in it: write the set (for some $x_1,x_2\\in[0,1]$ with $x_1<x_2$)")

/-- The letters of which the clause `is` says what they are before a condition on them: `x` of `every real number $x$ satisfies $y<x+1$`, `Let $x$ be a real number that satisfies …` and
`$x$ is a real number that satisfies …`. A range behind the condition does not introduce them, `for all $y<x$`. -/
def describedBefore (is : Items) : List Codes :=
  let subject := is.takeWhile fun i => !i.isIn [w!"is", w!"are"]
  let rest := is.drop subject.length
  phraseLetters is ++ if rest.any (·.isIn [w!"that", w!"which", w!"satisfying", w!"with", w!"such"]) then
    subject.flatMap fun i => match i with | .mt ts => (singles ts).getD [] | _ => [] else []

/-- The letters of which an earlier clause of a condition says what they are: `x` of `Suppose that $x$ is a real number and $f(y)>f(x)$`. A range behind the last
clause does not introduce them, `for all $y\ne x$`. Not the letters of terms, `$x_i\ne x_j$ and $y_i\ne y_j$ for all $i\ne j$`, nor those of a claim, `Then $x$ and
$y$ are positive and $f(x)<f(y)$ for all $x<y$`. -/
def describedEarlier (is : Items) : List Codes :=
  let conds : List Codes := [w!"suppose", w!"assume", w!"if", w!"when", w!"whenever", w!"provided"]
  (List.range is.length).flatMap fun k =>
    if !((is.take k).reverse.find? (·.isIn (w!"then" :: conds))).any (·.isIn conds) then [] else
    let r := is.drop k
    let subject := r.takeWhile fun i => i.isM || i.isIn [[44], w!"and"]
    let names := subject.map fun i => match i with | .mt ts => singles ts | _ => some []
    let begins : Bool := (is[k - 1]?).any (·.isIn ([[44], w!"and", w!"that"] ++ conds))
    if begins && r.head?.any (·.isM) && names.all (·.isSome) && (r.drop subject.length).head?.any (·.isIn [w!"is", w!"are"]) && (clausesOf r).length > 1 then
      names.flatMap (·.getD []) else []

/-- `for $i=1,\dots,n$`, `for every $i=1,\dots,n$`: `for all $i\in\{1,\dots,n\}$`. `$x_i\neq x_j$ for all $i\neq j$`: `for all $i$ and $j$ with
$i\neq j$`, where the words introduce both letters. `for at least one $i$`: `for some $i$`. -/
def indexStep (c : Ctx) (is : Items) : Step :=
  -- (the letters in force, those that the sentence binds before its last clause, those that this clause describes, and those that the condition gives a noun: `If $x$ is a real number,
  -- then if $f(y)>f(x)$ for all $y\ne x$, …`)
  let boundBefore (q : Items) : List Codes :=
    let cs := clausesOf q
    c.avoid ++ lettersIn cs.dropLast.flatten ++ describedBefore (cs.getLast?.getD []) ++ describedEarlier q ++ ((introducedIn (front 4 q).1).filter (·.noun)).flatMap fun x => x.letters.map (·.1)
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := do
        let (q, out) ← quantifiedFor.find? fun e => starts e.1 (i :: rest)
        let r := (i :: rest).drop q.length
        let p := i.pos
        match r with
        | .mt ts :: more =>
          match rangeFormula ts with
          | some x => some (acc.reverse ++ say p out ++ [x] ++ more)
          | none =>
            match pairFormula (boundBefore acc.reverse) ts with
            | some (a, b, ends) =>
              -- (a letter that a sentence introduced which is not read is not one of this range, `$x<M$`)
              if !ends && (c.unread.contains (symKey a) || c.unread.contains (symKey b)) then none
              let ints := ends && Math.isIndexLetter (symKey a) && Math.isIndexLetter (symKey b)
              some (acc.reverse ++ say p out ++ (if ints then say p ph!"integers" else []) ++ [fm p [a]] ++ say p ph!"and" ++ [fm p [b]] ++
                say p ph!"with" ++ [.mt ts] ++ more)
            | none => if q == ph!"for at least one" then some (acc.reverse ++ say p out ++ r) else none
        | _ => if q == ph!"for at least one" then some (acc.reverse ++ say p out ++ r) else none
      -- (`there are $i<j$ with $x_i\ge x_j$`, `… for some $x_1<x_2$`)
      let named (_ : Unit) : Option Items := if !i.isIn [w!"there", w!"for"] then none else
        (allNamed (boundBefore acc.reverse) c.unread (i :: rest)).map (acc.reverse ++ ·)
      match here.orElse named with
      | some r => some r
      | none => go (i :: acc) rest
  -- (`$x_i\ge0$ whenever $i<j$`: the condition introduces both letters)
  let whenever : Step := (do
    let (a, _, r) ← cutLast [ph!", whenever", ph!"whenever"] is
    match r with
    | [.mt ts] =>
      let _ ← pairFormula (boundBefore a) ts
      some [a ++ say (posOf r) ph!"for all" ++ [.mt ts]]
    | _ => none : Option (List Items)).toList
  -- (`$x_i\ge0$, $i=1,\dots,n$.`)
  let last : Step := match is.reverse with
    | .mt ts :: .ot k :: .mt us :: before =>
      if k.tok != .punct 44 || !isStatement us then [] else
      match rangeFormula ts with
      | some x => [[before.reverse ++ [.mt us] ++ say k.pos ph!"for all" ++ [x]]]
      | none => []
    | _ => []
  (match go [] is with | some r => [[r]] | none => []) ++ whenever ++ last

/-- The letter `x` of the list `$x_1,\dots,x_n$`. -/
def listLetter (ts : List PTok) : Option PTok :=
  let b := bodyOf ts
  if !b.any (fun t => isDots [t]) then none else
  match listed ts, b with
  | some [_], t :: _ => some t
  | _, _ => none

/-- `$x_i$` with an index that nothing binds: the index. -/
def termIndex (bound : List Codes) (ts : List PTok) : Option PTok :=
  let ok (x i : PTok) : Option PTok :=
    if !(symKey x).isEmpty && Math.isIndexLetter (symKey i) && (symKey i).length == 1 && !bound.contains (symKey i) then some i else none
  match bodyOf ts with
  | [x, s, i] => if s.tok == .msym 95 then ok x i else none
  | [x, s, o, i, e] => if s.tok == .msym 95 && o.tok == .lbrace && e.tok == .rbrace then ok x i else none
  | _ => none

/-- Letters for indices that the text does not have. -/
def freshIndices (used : List Codes) (p : Nat) : List PTok :=
  ([105, 106, 107, 108, 109] : List Nat).filterMap fun ch => if used.contains [ch] then none else some ⟨.mvar ch, p, true⟩

/-- `$x_i\neq x_j$ for all $i$ and $j$ with $i\neq j$`, of the list with the letter `x`. -/
def differentTerms (x : PTok) (used : List Codes) (p : Nat) : Option Items :=
  match freshIndices used p with
  | i :: j :: _ =>
    let t (k : Tok) : PTok := ⟨k, p, true⟩
    some ([fm p [x, t (.msym 95), i, t (.cmd w!"neq"), x, t (.msym 95), j]] ++ say p ph!"for all" ++ [fm p [i]] ++ say p ph!"and" ++ [fm p [j]] ++
      say p ph!"with" ++ [fm p [i, t (.cmd w!"neq"), j]])
  | _ => none

/-- `$x_i\neq0$ for some $i$`, of the list with the letter `x`. -/
def nonzeroTerm (x : PTok) (used : List Codes) (p : Nat) : Option Items :=
  match freshIndices used p with
  | i :: _ =>
    let t (k : Tok) : PTok := ⟨k, p, true⟩
    some ([fm p [x, t (.msym 95), i, t (.cmd w!"neq"), t (.mnum 0)]] ++ say p ph!"for some" ++ [fm p [i]])
  | _ => none

/-- Where a clause ends: at the end of the sentence, before a comma, or before the words of the next one. -/
def clauseEnds (r : Items) : Bool := r.isEmpty || r.head?.any (·.isIn [[44], [59], w!"if", w!"then", w!"when", w!"whenever", w!"but"])

/-- The words after `is` or `are` up to the end of the clause, an adjective or two (`positive`, `not zero`), and the rest. -/
def shortPredicate (r : Items) : Option (Items × Items) :=
  let a := r.takeWhile fun x => match x with
    | .wd w _ => !goesOn.contains w || w == w!"not"
    | .ot t => t.tok == .punct 45
    | _ => false
  let more := r.drop a.length
  if a.isEmpty || a.length > 4 || !clauseEnds more || has [w!"distinct", w!"equal", w!"different", w!"coprime", w!"independent"] a then none else some (a, more)

/-- What is said of the terms of a list: `each $x_i$ is positive`, `all $x_i$ are positive` (`for all $i$`), `some $x_i$ is
positive`, `at least one of the numbers $x_1,\dots,x_n$ is positive` (`for some $i$`), `$x_1,\dots,x_n$ are pairwise distinct`,
`are not all zero`. `At least one of $a$ and $b$ is zero`: `$a$ is zero or $b$ is zero`. -/
def termsStep (c : Ctx) (is : Items) : Step :=
  let used := c.avoid ++ lettersIn is
  let alls := [ph!"all of the", ph!"all of", ph!"all the", ph!"all", ph!"each of the", ph!"each of", ph!"each", ph!"every", ph!"every one of the"]
  let somes := [ph!"at least one of the numbers", ph!"at least one of the", ph!"at least one of", ph!"at least one", ph!"some of the", ph!"some"]
  let nones := [ph!"none of the", ph!"none of", ph!"no"]
  let numbers (ws : List Codes) : List (List Codes) := [ws, ws ++ ph!"numbers", ws ++ ph!"integers", ws ++ ph!"terms", ws ++ ph!"real numbers"]
  let verb (i : Item) : Bool := i.isIn [w!"is", w!"are"]
  let forIndex (p : Nat) (term : Item) (isAll : Bool) (i : PTok) (a : Items) : Items :=
    [term] ++ say p ph!"is" ++ a ++ say p (if isAll then ph!"for all" else ph!"for some") ++ [fm p [i]]
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := do
        let p := i.pos
        let is' := i :: rest
        let before := acc.reverse
        -- (`no $x_i$ is zero`: there is no `i` such that it is)
        let none? : Option Items := do
          let ws ← (nones.flatMap numbers).find? fun ws => starts ws is' && (is'[ws.length]?).any (·.isM)
          let .mt ts :: v :: r' := is'.drop ws.length | none
          if !verb v then none
          let (a, more) ← shortPredicate r'
          let (term, ix) ← match termIndex (c.avoid ++ lettersIn before) ts, listLetter ts with
            | some ix, _ => some (Item.mt ts, ix)
            | _, some x => ((freshIndices used p).head?).map fun ix => (fm p [x, ⟨.msym 95, p, true⟩, ix], ix)
            | none, none => none
          some (before ++ say p ph!"there is no" ++ [fm p [ix]] ++ say p ph!"such that" ++ [term] ++ say p ph!"is" ++ a ++ more)
        if none?.isSome then return ← none?
        let phrase := ((alls.flatMap numbers).map (·, true) ++ (somes.flatMap numbers).map (·, false)).find? fun e =>
          starts e.1 is' && (is'[e.1.length]?).any (·.isM)
        match phrase with
        | some (ws, isAll) =>
          -- (`for all $i$` is a binder)
          if before.getLast?.any (·.isIn [w!"for", w!"with", w!"of", w!"that"]) && !(before.getLast?.any (·.key == w!"that")) then none
          let r := is'.drop ws.length
          match r with
          | .mt ts :: v :: r' =>
            if verb v then
              let (a, more) ← shortPredicate r'
              match termIndex (c.avoid ++ lettersIn before) ts, listLetter ts with
              | some ix, _ => some (before ++ forIndex p (.mt ts) isAll ix a ++ more)
              | _, some x => do
                let ix ← (freshIndices used p).head?
                some (before ++ forIndex p (fm p [x, ⟨.msym 95, p, true⟩, ix]) isAll ix a ++ more)
              | none, none => none
            else if ws == ph!"at least one of" then
              -- (two or three objects, `$a$ and $b$`, `$a$, $b$ and $c$`)
              let subj := r.takeWhile fun x => x.isM || x.isIn [[44], w!"and", w!"or"]
              let ms := subj.filter (·.isM)
              let v ← r[subj.length]?
              if ms.length < 2 || !v.isIn [w!"is"] || ms.any (fun m => match m with | .mt ts => isStatement ts | _ => true) then none
              let (a, more) ← shortPredicate (r.drop (subj.length + 1))
              if before.any (fun x => !x.isIn [w!"then", [44], w!"suppose", w!"assume", w!"that", w!"if", w!"we", w!"have"] && !x.isM) then none
              some (before ++ ((ms.map fun m => [m] ++ say p ph!"is" ++ a).intersperse (say p ph!"or")).flatten ++ more)
            else none
          | _ => none
        | none => match is' with
          | .mt ts :: v :: r =>
            let x ← listLetter ts
            if v.key != w!"are" || !subjectStarts false before then none
            match after [ph!"pairwise distinct", ph!"mutually distinct", ph!"all distinct", ph!"distinct", ph!"pairwise different", ph!"all different"] r with
            | some more => if clauseEnds more then (differentTerms x used p).map (before ++ · ++ more) else none
            | none => match after [ph!"not all zero", ph!"not all equal to zero", ph!"not all equal to $"] r with
              | some more => if clauseEnds more then (nonzeroTerm x used p).map (before ++ · ++ more) else none
              | none => none
          | _ => none
      match here with
      | some r => some r
      | none => go (i :: acc) rest
  match go [] is with | some r => [[r]] | none => []

/-- `Let $x_1,\dots,x_n$ be pairwise distinct real numbers.`, `Let $a$ and $b$ be real numbers, not both zero.`: the objects, and
what is said of them together. -/
def togetherStep (c : Ctx) (is : Items) : Step := (do
  let r ← after [ph!"let"] is
  let (subj, _, np) ← cut [ph!"be"] r
  let ms := subj.filterMap fun x => match x with | .mt ts => some ts | _ => none
  if ms.isEmpty || subj.any (fun x => !(x.isM || x.isIn [[44], w!"and"])) || np.isEmpty then none
  let p := posOf is
  let used := c.avoid ++ lettersIn is
  let t (k : Tok) : PTok := ⟨k, p, true⟩
  let whole : Option PTok := match ms with | [ts] => listLetter ts | _ => none
  let ls : List Codes := ms.flatMap fun ts => (singles ts).getD []
  let toks ← ls.mapM Grammar.nameTok
  if whole.isNone && toks.length < 2 then none
  let objs (np : Items) : Items := say p ph!"let" ++ subj ++ say p ph!"be" ++ np
  let nonzero : Option Items := match whole with
    | some x => nonzeroTerm x used p
    | none => some ((toks.map fun k => [fm p [t k, t (.cmd w!"neq"), t (.mnum 0)]]).intersperse (say p ph!"or")).flatten
  let differ : Option Items := match whole, toks with
    | some x, _ => differentTerms x used p
    | none, [a, b] => some [fm p [t a, t (.cmd w!"neq"), t b]]
    | none, [a, b, d] => some ([fm p [t a, t (.cmd w!"neq"), t b]] ++ say p ph!"," ++ [fm p [t b, t (.cmd w!"neq"), t d]] ++ say p ph!"and" ++
        [fm p [t a, t (.cmd w!"neq"), t d]])
    | _, _ => none
  -- (a phrase at the end, after a comma)
  let atEnd (ps : List (List Codes)) : Option Items := match cutLast (ps.map fun w => ph!"," ++ w) np with
    | some (a, _, []) => some a
    | _ => none
  match atEnd [ph!"not all zero", ph!"not both zero", ph!"not all equal to zero", ph!"not both equal to zero", ph!"not all of them zero"] with
  | some a => some [objs a, say p ph!"suppose that" ++ (← nonzero)]
  | none => match atEnd [ph!"pairwise distinct", ph!"all distinct", ph!"mutually distinct", ph!"distinct", ph!"all different"] with
    | some a => some [objs a, say p ph!"suppose that" ++ (← differ)]
    | none => match after [ph!"pairwise distinct", ph!"mutually distinct", ph!"distinct"] np with
      | some a =>
        if whole.isNone && toks.length == 2 then none
        some [objs a, say p ph!"suppose that" ++ (← differ)]
      | none =>
        -- (`real numbers, all positive`)
        let (a, _, adj) ← cutLast [ph!", all", ph!", both"] np
        if adj.isEmpty || adj.length > 3 || !eachAdjective adj || adj.any (fun x => match x with | .wd w _ => goesOn.contains w | .ot k => k.tok != .punct 45 | _ => true) then none
        some [objs a, say p ph!"suppose that" ++ subj ++ say p ph!"are" ++ adj] : Option (List Items)).toList

/-- `monotonically increasing`, `monotone decreasing`: `increasing`, `decreasing`. -/
def monotoneStep (is : Items) : Step :=
  match (List.range is.length).find? fun k => (is[k]?).any (·.isIn [w!"monotonically", w!"monotone", w!"monotonic"]) &&
      (is[k + 1]?).any (·.isIn [w!"increasing", w!"decreasing", w!"nondecreasing", w!"nonincreasing"]) with
  | some k => [[is.take k ++ is.drop (k + 1)]]
  | none => []

/-- Phrases with a shorter one that says the same: `bounded from above`, `satisfies either $A$ or $B$`, `converges to the limit $L$`, `does not
converge` (`is not convergent`). In the statement of a result `one can find an integer $n$ with …` says that there is one (in a proof it chooses
one). -/
def shorterStep (c : Ctx) (is : Items) : Step :=
  let ends (r : Items) : Bool := r.isEmpty || r.head?.any (·.isIn [[44], [59]])
  let find : List (List Codes) := [ph!"one can find", ph!"we can find", ph!"one can always find", ph!"we can always find"]
  let cutLimit (r : Items) : Option Items := after [ph!"converges to the limit", ph!"tends to the limit"] r
  let rec go : Nat → Items → Items
    | 0, is => is
    | _ + 1, [] => []
    | f + 1, i :: r =>
      let p := i.pos
      let all := i :: r
      let keep := i :: go f r
      match after [ph!"bounded from"] all with
      | some (.wd w t :: x) => if w == w!"above" || w == w!"below" then say p ph!"bounded" ++ .wd w t :: go f x else keep
      | _ => match after [ph!"satisfies either", ph!"satisfy either"] all with
        | some (.mt a :: .wd o t :: .mt b :: x) => if o == w!"or" && ends x then i :: .mt a :: .wd o t :: .mt b :: go f x else keep
        | _ => match cutLimit all with
          | some (.mt l :: x) => i :: say p ph!"to" ++ .mt l :: go f x
          | _ => match after [ph!"does not converge"] all with
          | some x => if ends x || x.head?.any (·.isIn [w!"and", w!"or", w!"if", w!"iff", w!"when", w!"whenever", w!"unless"]) then
              say p ph!"is not convergent" ++ go f x else keep
          | _ => match after [ph!"does not tend to"] all with
          | some (.mt l :: x) => say p ph!"does not converge to" ++ .mt l :: go f x
          | _ => if !c.inResult || c.inProof then keep else match after find all with
            | some (x :: y) => if x.isM || x.isIn [w!"a", w!"an"] then say p ph!"there is" ++ go f (x :: y) else keep
            | _ => keep
  let out := go (is.length + 1) is
  if out == is then [] else [[out]]

/-- `$f$ is bounded and attains its maximum`, `$n^2$ is positive and exceeds $25$`: the subject, a formula or several of them, is named again before
the second verb. Not after a relative clause (`$x$ is an element that lies in $A$ and has order $5$`), whose verb the second one may go on. -/
def sameSubjectStep (is : Items) : Step :=
  let at' (i : Nat) : Option Items := do
    let b := is.drop i
    let run := b.takeWhile fun x => x.isM || x.isIn [[44], w!"and"]
    let ms := run.filterMap fun x => match x with | .mt ts => some ts | _ => none
    let r := b.drop run.length
    let verbs := if ms.length == 1 then singularVerbs else pluralVerbs
    if !(b.head?.any (·.isM)) || !(run.getLast?.any (·.isM)) || ms.any isStatement || !r.head?.any (·.isIn verbs) || !subjectStarts (ms.length == 1) (is.take i) then none
    let k ← (List.range r.length).find? fun k => (r[k]?).any (·.key == w!"and") && (r[k + 1]?).any (·.isIn verbs)
    let vp := dropCommaEnd (r.take k)
    let links : List Codes := [w!"if", w!"iff", w!"or", w!"when", w!"whenever", w!"unless", w!"provided", w!"that", w!"which", w!"whose", w!"where", w!"such",
      w!"then", w!"for", w!"so", w!"there", w!"but", w!"both", w!"either", w!"neither", [44], [59]]
    if vp.length < 2 || has (verbWords ++ links) (vp.drop 1) then none
    -- (`$n^2$ is even if $n$ is even and is odd if $n$ is odd`: the second verb has a condition of its own, and its subject is not that of the first condition)
    let conditions : List Codes := [w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided"]
    let before := match (is.take i).getLast? with | some l => if l.key == w!"that" then (is.take i).dropLast else is.take i | none => []
    if before.getLast?.any (·.isIn conditions) && has conditions ((r.drop (k + 2)).takeWhile fun x => !x.isIn [[44], [59], w!"then"]) then none
    some (is.take i ++ run ++ vp ++ say (posOf (r.drop k)) ph!"and" ++ run ++ r.drop (k + 1))
  ((List.range is.length).findSome? at').toList.map ([·])

/-- Formulas joined by commas and one `and`: `$x$ and $y$`, `$x$, $y$, and $z$`. -/
def joinedFormulas : Items → Bool
  | [.mt _, .wd a _, .mt _] => a == w!"and"
  | [.mt _, .ot t, .wd a _, .mt _] => t.tok == .punct 44 && a == w!"and"
  | .mt _ :: .ot t :: .mt x :: r => t.tok == .punct 44 && joinedFormulas (.mt x :: r)
  | _ => false

/-- Verbs that a subject of several objects has of each of them: `$x$ and $y$ belong to $A$`. (Not `$x$ and $y$ commute`, `$x$ and $y$ generate $G$`,
`$f$ and $g$ have a zero`.) -/
def eachVerbs : List Codes := [w!"belong", w!"lie", w!"contain", w!"divide", w!"equal", w!"exceed", w!"converge", w!"diverge", w!"vanish", w!"exist",
  w!"attain"]

/-- `$x$ and $y$ belong to $A$`, `both $a$ and $b$ divide $c$`, `$(a_n)$ and $(b_n)$ do not converge`: a statement about each of them,
`$x$ belongs to $A$ and $y$ belongs to $A$`. -/
def eachVerbStep (is : Items) : Step :=
  let conditions : List Codes := [w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"only", w!"for", w!"implies", w!"imply"]
  let stops : List Codes := conditions ++ [[44], [59], w!"and", w!"or", w!"then", w!"where", w!"but", w!"so", w!"hence", w!"such", w!"that", w!"which",
    w!"while", w!"whereas", w!"since", w!"because", w!"as"]
  let at' (i : Nat) : Option Items := do
    let b := is.drop i
    let b1 := (after [ph!"both"] b).getD b
    let run := b1.takeWhile fun x => x.isM || x.isIn [[44], w!"and"]
    let r := b1.drop run.length
    let r := (after [ph!"both", ph!"all"] r).getD r
    let (no, r) := match after [ph!"do not"] r with | some r => (true, r) | none => (false, r)
    let .wd v tv :: r := r | none
    let f ← verbForms.find? (·.2 == v)
    -- (`$x,y$ belong to $A$`)
    let several : Option (List Item) := match run with
      | [.mt ts] => (singles ts).bind fun ls => if ls.length < 2 then none else some (((bodyOf ts).filter (·.tok != .msym 44)).map fun t => fm tv.pos [t])
      | _ => none
    let ms ← if joinedFormulas run then some (run.filter (·.isM)) else several
    if !eachVerbs.contains v || !opensSubject false (is.take i) || ms.any (fun x => match x with | .mt ts => isStatement ts | _ => false) then none
    let vp := r.takeWhile fun x => !x.isIn stops
    let tail := r.drop vp.length
    -- (`converge to $a$ and $b$`: no statement about each. `$x$ and $y$ belong to $A$ and $z>0$`: another statement after it)
    let goes : Bool := match tail with | i :: t => !(i.key == w!"or" || (i.key == w!"and" && !startsClause t)) | [] => true
    if !goes || has [w!"respectively", w!"both", w!"their", w!"each", w!"other"] (vp.drop 1) || has [w!"respectively"] tail then none
    if vp.isEmpty && ![w!"converge", w!"diverge", w!"vanish", w!"exist"].contains v then none
    -- (`$A$ and $B$ contain a real number $x$`: the same `x`, or one for each of them)
    if !(phraseLetters vp ++ announced (fun _ => true) vp).isEmpty then none
    let p := tv.pos
    let vp := match vp with | .wd w t :: more => if v == w!"attain" && w == w!"their" then say t.pos ph!"its" ++ more else vp | _ => vp
    let one (m : Item) : Items := m :: (if no then say p [w!"does", w!"not", v] else say p [f.1]) ++ vp
    -- (a condition after them is one of both)
    let mark : Items := if tail.head?.any (·.isIn conditions) then say p ph!"both" else []
    if !mark.isEmpty && ms.length != 2 then none
    some (is.take i ++ mark ++ ((ms.map one).intersperse (say p ph!"and")).flatten ++ tail)
  ((List.range is.length).findSome? at').toList.map ([·])

/-- The equations behind `by` in the definition of a sequence, with the commas and `and` between them, and what stands after them: `Let $(a_n)$ be defined by $a_0=1$ and
$a_n=2a_{n-1}$ for $n\ge1$.`, `Let $(a_n)_{n\ge0}$ be the sequence given by …`. -/
def definingEquations (is : Items) : Option (Items × Items) := do
  let .mt s :: r ← after [ph!"let the sequence", ph!"let"] is | none
  -- (the letter of `$(a_n)$`, `$(a_n)_{n\ge1}$`, `$a_n$`)
  let a ← ((bodyOf s).dropWhile (·.tok == .msym 40)).head?
  let r ← after [ph!"be the sequence", ph!"be"] r
  let r ← after [ph!"defined by", ph!"given by", ph!"defined recursively by", ph!"given recursively by", ph!"recursively defined by"] r
  let eqs := r.takeWhile fun x => x.isM || x.isIn [[44], w!"and"]
  let isEquation (x : Item) : Bool := match x with
    | .mt ts => [[Tok.msym 61], [Tok.cmd w!"coloneqq"]].contains (relsOf ts) && (bodyOf ts).head?.any (·.tok == a.tok)
    | _ => true
  if eqs.isEmpty || !eqs.all isEquation then none
  some (eqs, r.drop eqs.length)

/-- `Let $(a_n)$ be defined by $a_n=2a_{n-1}$ for $n\ge1$.` in the form `Let $a_n=2a_{n-1}$ for $n\ge1$.`: a recursion that asks for a value that nothing gives is not read
(`Flex.recursionForm`), and the finding about this form names the value. A letter that is in force would be defined a second time. -/
def recursionAlone (c : Ctx) (is : Items) : Step := (do
  let (eqs, more) ← definingEquations is
  let .mt ts ← (eqs.filter (·.isM)).getLast? | none
  let (x :: u :: g, _, r) ← splitTop isRelTok (bodyOf ts) | none
  let (_, []) ← takeGroup g | none
  let [.mt range] := more.dropWhile (·.isIn [w!"for", w!"all", w!"every", w!"each", w!"integer", w!"integers"]) | none
  if u.tok != .msym 95 || !r.any (·.tok == x.tok) || c.avoid.contains (symKey x) || c.unread.contains (symKey x) ||
      !(relsOf range).any fun t => isGe t || t == .msym 62 then none
  some [say (posOf is) ph!"let" ++ eqs ++ more] : Option (List Items)).toList

/-- `Let $(a_n)$ be the sequence defined by $a_n=\frac1n$ for $n\ge1$.`, `Define the sequence $(a_n)$ by …`, `Consider the sequence $a_n=\frac1n$, $n\ge1$.`: one formula gives every
term of a new sequence, `Let $a_n=\frac1n$ for $n\ge1$.` The range may stand at the sequence, `$(a_n)_{n\ge1}$` and `$(a_n)_{n=1}^\infty$`. Without a range, only in a result, where
the finding about it is of use. -/
def sequenceAlone (c : Ctx) (is : Items) : Step := (do
  let isEquation (ts : List PTok) : Bool := [[Tok.msym 61], [Tok.cmd w!"coloneqq"]].contains (relsOf ts)
  let one (front links : List (List Codes)) : Option (List PTok × Items) := do
    let .mt s :: r ← after front is | none
    some (bodyOf s, ← after links r)
  let byWords : List (List Codes) := [ph!"defined by", ph!"given by"]
  let (s, r) ←
    one [ph!"let the sequence"] (byWords.map (w!"be" :: ·)) <|>
    one [ph!"let"] ((byWords ++ [[w!"with"]]).map (ph!"be the sequence" ++ ·) ++ byWords.map (ph!"be a sequence" ++ ·) ++ byWords.map (w!"be" :: ·)) <|>
    one [ph!"the sequence"] (byWords.map (w!"is" :: ·)) <|>
    one [ph!"define the sequence", ph!"define a sequence", ph!"define"] [[w!"by"]] <|>
    one [ph!"consider the sequence"] (byWords ++ [[w!"with"]]) <|> (do
      let .mt s :: r ← after [ph!"consider the sequence"] is | none
      if isEquation s then some ((bodyOf s).takeWhile (!isRelTok ·.tok), .mt s :: r) else none)
  let .mt ts :: more := r | none
  -- (the letter and the index of `a_n`)
  let term (l : List PTok) : Option (PTok × PTok) := do
    let x :: u :: g := l | none
    let (g, []) ← takeGroup g | none
    let [n] := unbrace g | none
    if u.tok != .msym 95 || !Math.isIndexLetter (symKey n) then none
    some (x, n)
  let (inner, behind) : List PTok × List PTok := match s with
    | o :: rest =>
      -- (`$(a_n)$` and `$\{a_n\}$`)
      let close : Option Tok := if o.tok == .msym 40 then some (.msym 41) else if o.tok == .csym 123 then some (.csym 125) else none
      match close with
      | some e => (rest.takeWhile (·.tok != e), (rest.dropWhile (·.tok != e)).drop 1)
      | none => (s, [])
    | [] => ([], [])
  let (x, n) ← term inner
  let (l, _, value) ← splitTop isRelTok (bodyOf ts)
  let (y, m) ← term l
  if !isEquation ts || y.tok != x.tok || m.tok != n.tok || value.any (·.tok == x.tok) || c.avoid.contains (symKey x) || c.unread.contains (symKey x) then none
  -- (the range at the sequence)
  let range : List PTok ← match behind with
    | [] => some []
    | u :: g => do
      let (g, up) ← takeGroup g
      let g := unbrace g
      if u.tok != .msym 95 || !(g.head?.any (·.tok == n.tok)) then none
      match up with
      | [] => if (relsOf (formulaOf 0 g)).all fun t => isGe t || t == .msym 62 || t == .cmd w!"in" then some g else none
      | h :: i => do
        let (i, []) ← takeGroup i | none
        let [a, e, k] := g | none
        if h.tok != .msym 94 || (unbrace i).map (·.tok) != [.cmd w!"infty"] || e.tok != .msym 61 then none
        some [a, { e with tok := .cmd w!"ge" }, k]
  let p := posOf is
  let own : Items := if range.isEmpty then [] else say p ph!"for" ++ [fm p range]
  let same : Bool := match more.getLast? with | some (.mt r) => (bodyOf r).map (·.tok) == range.map (·.tok) | _ => false
  if (more.isEmpty && range.isEmpty && !c.inResult) || (!more.isEmpty && !range.isEmpty && !same) then none
  -- (`… for $n\ge1$`, `…, $n\ge1$`)
  if !more.isEmpty && !(more.head?.any (·.key == w!"for") || (match more with | [k, .mt _] => k.key == [44] | _ => false)) then none
  if has [w!"and", w!"or", w!"let", w!"where", w!"which", w!"such", w!"with", w!"if", w!"then", w!"so"] more then none
  some [say p ph!"let" ++ [.mt ts] ++ (if more.isEmpty then own else more)] : Option (List Items)).toList

/-- A sentence with `sequenceAlone`, in front of every other step: `$(a_n)_{n\ge1}$` would be a given sequence, and `$a_n=\frac1n$` a condition on it. -/
def sequencePlain (avoid unread : List Codes) (inResult : Bool) (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  match sequenceAlone { avoid, unread, inResult } (items body) with
  | [[s]] => flat s ++ toks.drop body.length
  | _ => toks

/-- `Let $a_1=1$ and $a_{n+1}=2a_n$ for $n\ge1$.`, `Define $a_1=1$ and …`, `Let $a_1=1$ and let …`: `Let $(a_n)$ be defined by $a_1=1$ and …`. The equations are about one new
letter, some of them with its index and one with a numeral. -/
def recursionStep (c : Ctx) (is : Items) : Step := (do
  let r ← after [ph!"let", ph!"set", ph!"put", ph!"define", ph!"we set", ph!"we put", ph!"we define"] is
  -- (`and let $a_{n+1}=2a_n$`)
  let again (x : Item) : Bool := x.isIn [w!"let", w!"set", w!"put", w!"define"]
  let run := r.takeWhile fun x => x.isM || x.isIn [[44], w!"and"] || again x
  let eqs := run.filter (!again ·)
  let more := r.drop run.length
  if !more.head?.any (·.key == w!"for") || has [w!"let", w!"suppose", w!"assume", w!"be"] more then none
  -- (the letter and the subscript of the left side)
  let term (ts : List PTok) : Option (PTok × List PTok) := do
    let (x :: u :: g, e, _) ← splitTop isRelTok (bodyOf ts) | none
    let (g, []) ← takeGroup g | none
    if e.tok != .msym 61 || u.tok != .msym 95 || (single (formulaOf 0 [x])).isNone then none
    some (x, unbrace g)
  let ts ← (eqs.filterMap fun x => match x with | .mt ts => some ts | _ => none).mapM term
  let (x, _) ← ts.head?
  let numeral (g : List PTok) : Bool := match g with | [t] => (match t.tok with | .mnum _ => true | _ => false) | _ => false
  let i ← ((ts.filter fun t => !numeral t.2).flatMap (·.2)).find? fun t => Math.isIndexLetter (symKey t)
  if ts.any (fun t => t.1.tok != x.tok) || !ts.any (numeral ·.2) || c.avoid.contains (symKey x) || c.unread.contains (symKey x) ||
      ts.any (fun t => !numeral t.2 && !(letters (formulaOf 0 t.2)).all (· == symKey i)) then none
  let p := posOf is
  let t (k : Tok) : PTok := ⟨k, p, true⟩
  some [say p ph!"let" ++ [fm p [t (.msym 40), x, t (.msym 95), i, t (.msym 41)]] ++ say p ph!"be defined by" ++ eqs ++ more] : Option (List Items)).toList

/-- The tokens up to the bracket that closes the one before them, and those after that bracket. -/
def toClosing : Nat → List PTok → Option (List PTok × List PTok)
  | _, [] => none
  | d, t :: r =>
    let s := bracketStep t.tok
    if d == 0 && s.2 == 1 then some ([], r) else (toClosing (d + s.1 - s.2) r).map fun (a, b) => (t :: a, b)

/-- The letter is an argument of a function in the formula: `x` in `f(x)>0`, `f'(x+1)=0`. -/
def isArgument (x : Codes) (ts : List PTok) : Bool :=
  let rec go : Bool → List PTok → Bool
    | _, [] => false
    | name, t :: r =>
      (name && t.tok == .msym 40 && (match toClosing 0 r with
        | some (a, _) => (letters a).contains x
        | none => false)) ||
      go (match t.tok with | .mvar _ | .msym 39 => true | .cmd n => isLetterCmd n | _ => false) r
  go false (bodyOf ts)

/-- `$f\ge0$ on $D$`, `$f=g$ on $D$`: the relation between the values at every point of the set `D`, as one formula; `$f(x)>0$ on $D$`, with an
argument that nothing else introduces: `$f(x)>0$ for all $x\in D$`. -/
def onStep (c : Ctx) (is : Items) : Step :=
  let merge (l : Items) (k : Nat) : Option Items := do
    let some (.mt φ) := l[k]? | none
    let some (.wd w _) := l[k + 1]? | none
    let some (.mt d) := l[k + 2]? | none
    let rs := relsOf φ
    if w != w!"on" || rs.isEmpty || !(rs.all fun t => isBound t || t == .msym 61 || [w!"equiv", w!"ne", w!"neq"].any (t == .cmd ·)) then none
    if isSignature φ || !(relsOf d).isEmpty || (bodyOf d).isEmpty || (bodyOf φ).isEmpty then none
    -- (`on $D$` ends its clause)
    let ends : Bool := match l[k + 3]? with
      | none => true
      | some (.wd v _) => [w!"and", w!"or", w!"but", w!"if", w!"then", w!"when", w!"whenever", w!"where", w!"for", w!"implies", w!"while"].contains v
      | some (.ot t) => [Tok.punct 44, .punct 46, .punct 59, .punct 41].contains t.tok
      | some (.mt _) => false
    if !ends then none
    let p := posOf (l.drop k)
    let m (t : Tok) : PTok := ⟨t, p, true⟩
    -- (a letter that the sentence introduces before is no such argument: `Let $x\in A$. …`)
    let before := (l.take k).flatMap fun i => match i with
      | .mt ts => ((introOf ts).map fun (ns, _, _) => ns.flatMap letters).getD []
      | _ => []
    match (new c φ).filter fun x => isArgument x φ && !Math.isMarked x && !(letters d).contains x && !before.contains x with
    | [] => some (l.take k ++ [fm p ([m (.cmd w!"@on"), m .lbrace] ++ bodyOf φ ++ [m .rbrace, m .lbrace] ++ bodyOf d ++ [m .rbrace])] ++ l.drop (k + 3))
    | [x] => do
      let t ← Grammar.nameTok x
      some (l.take (k + 1) ++ say p ph!"for all" ++ [fm p ([m t, m (.cmd w!"in")] ++ bodyOf d)] ++ l.drop (k + 3))
    | _ => none
  let out := (List.range is.length).reverse.foldl (fun l k => (merge l k).getD l) is
  if out == is then [] else [[out]]

/-- `$a$ is a positive number`, `$m$ and $n$ are not even numbers`: `$a$ is positive`, `$m$ and $n$ are not even`. -/
def numberPredicate (is : Items) : Step :=
  let adjs : List (List Codes) := [ph!"strictly positive", ph!"strictly negative", ph!"positive", ph!"negative", ph!"nonnegative", ph!"nonpositive",
    ph!"non - negative", ph!"non - positive", ph!"nonzero", ph!"even", ph!"odd"]
  let ends : List Codes := [[44], [59], w!"and", w!"or", w!"but", w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"for", w!"then",
    w!"while", w!"whereas", w!"only", w!"exactly", w!"precisely"]
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := do
        if !i.isIn [w!"is", w!"are"] then none
        let (no, r) : Items × Items := match rest with | .wd w t :: r => if w == w!"not" then ([.wd w t], r) else ([], rest) | _ => ([], rest)
        let r := (after [ph!"a", ph!"an"] r).getD r
        let a ← adjs.find? (starts · r)
        let .wd n _ :: t := r.drop a.length | none
        if !(n == w!"number" || n == w!"numbers") || !(t.head?.all (·.isIn ends)) then none
        some (acc.reverse ++ i :: no ++ r.take a.length ++ t)
      match here with
      | some r => some r
      | none => go (i :: acc) rest
  (go [] is).toList.map ([·])

/-- `strictly greater than`, `strictly less than`, `a strictly positive real number`: the comparison is strict without the word. -/
def strictStep (is : Items) : Step :=
  let rec go : Items → Items
    | i :: j :: k :: r =>
      if i.key == w!"strictly" && ((j.isIn [w!"greater", w!"less", w!"larger", w!"smaller", w!"bigger"] && k.key == w!"than") ||
          (j.isIn [w!"positive", w!"negative"] && k.isIn [w!"real", w!"integer", w!"integers", w!"rational", w!"number", w!"numbers", w!"constant",
            w!"constants"])) then j :: k :: go r
      else i :: go (j :: k :: r)
    | is => is
  let out := go is
  if out == is then [] else [[out]]

/-- `$f$ is identically zero`, `$f$ is identically equal to $2$`, `$f$ is not identically zero`: `$f\equiv0$`, `$f\equiv2$`, `$f\not\equiv0$`, which
speak of the points of the domain of $f$. -/
def equivStep (is : Items) : Step :=
  let sign (f : List PTok) (p : Nat) (no : Bool) (v : List PTok) : Item :=
    fm p (bodyOf f ++ (if no then [⟨.cmd w!"not", p, true⟩] else []) ++ [⟨.cmd w!"equiv", p, true⟩] ++ v)
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, .mt f :: rest =>
      let p := (Item.mt f).pos
      if !(defHead (bodyOf f)).any (·.args.isEmpty) then go (.mt f :: acc) rest else
      match after [ph!"is identically zero", ph!"is identically equal to zero"] rest, after [ph!"is not identically zero"] rest,
          after [ph!"is identically equal to", ph!"is identically"] rest with
      | some r, _, _ => some (acc.reverse ++ sign f p false [⟨.mnum 0, p, true⟩] :: r)
      | _, some r, _ => some (acc.reverse ++ sign f p true [⟨.mnum 0, p, true⟩] :: r)
      | _, _, some (.mt v :: r) => if isStatement v then go (.mt f :: acc) rest else some (acc.reverse ++ sign f p false (bodyOf v) :: r)
      | _, _, _ => go (.mt f :: acc) rest
    | acc, i :: rest => go (i :: acc) rest
  (go [] is).toList.map ([·])

/-- `$f$ vanishes identically`: `$f$ is identically zero`. `$f$ does not vanish identically`: `$f$ is not identically zero`. -/
def vanishStep (is : Items) : Step :=
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      match after [ph!"vanishes identically"] (i :: rest), after [ph!"does not vanish identically"] (i :: rest) with
      | some r, _ => some (acc.reverse ++ say i.pos ph!"is identically zero" ++ r)
      | _, some r => some (acc.reverse ++ say i.pos ph!"is not identically zero" ++ r)
      | _, _ => go (i :: acc) rest
  (go [] is).toList.map ([·])

/-- `$f$ vanishes at $a$`, `$f$ does not vanish at $a$`, `$f$ vanishes at $a$ and $b$`: `$f(a)=0$`, `$f(a)\ne0$`, `$f(a)=0$ and $f(b)=0$`. -/
def vanishAtStep (is : Items) : Step :=
  let ends (r : Items) : Bool := r.isEmpty || r.head?.any (·.isIn [[44], [59], w!"and", w!"or", w!"but", w!"if", w!"iff", w!"then", w!"when", w!"whenever",
    w!"unless", w!"for", w!"implies", w!"only", w!"provided"])
  let point (a : List PTok) : Bool := !isStatement a && !(bodyOf a).isEmpty && (splitTop (· == .msym 44) (bodyOf a)).isNone && (mapName a).isNone
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := do
        let .mt f := i | none
        let (no, r) ← match after [ph!"vanishes at"] rest, after [ph!"does not vanish at"] rest with
          | some r, _ => some (false, r)
          | _, some r => some (true, r)
          | _, _ => none
        let p := i.pos
        let t (k : Tok) : PTok := ⟨k, p, true⟩
        let b := bodyOf f
        let head := if (defHead b).any (·.args.isEmpty) && (splitTop (· == .msym 43) b).isNone then b else t (.msym 40) :: b ++ [t (.msym 41)]
        if isStatement f || (mapName f).isSome || (splitTop (· == .msym 44) b).isSome then none
        let value (a : List PTok) : Item := fm p (head ++ t (.msym 40) :: bodyOf a ++ [t (.msym 41)] ++ (if no then [t (.cmd w!"ne")] else [t (.msym 61)]) ++ [t (.mnum 0)])
        let .mt a :: r := r | none
        if !point a then none
        match r with
        | .wd w tw :: .mt b' :: r' =>
          if w == w!"and" && point b' && ends r' && !no then some (acc.reverse ++ value a :: .wd w tw :: value b' :: r')
          else if ends r && (w != w!"and" || isStatement b' || !ends r') then some (acc.reverse ++ value a :: r) else none
        | _ => if ends r then some (acc.reverse ++ value a :: r) else none
      match here with
      | some r => some r
      | none => go (i :: acc) rest
  (go [] is).toList.map ([·])

/-- The terms of the sequence that a formula names, `a_n` for `$(a_n)$`, `$(a_n)_{n\ge1}$` and `$\{a_n\}$`, or a formula of terms, `$a_n+b_n$`. -/
def termsOfSequence (ts : List PTok) : Option (List PTok) :=
  let b := bodyOf ts
  let indexed (x : List PTok) : Bool := (List.range x.length).any fun i =>
    [3, 5].any fun k => (termIndex [] (formulaOf 0 ((x.drop i).take k))).isSome
  let inner : Option (List PTok) := match b with
    | o :: r => if o.tok == .msym 40 || o.tok == .csym 123 then
        (match toClosing 0 r with
        | some (x, more) => if more.isEmpty || more.head?.any (·.tok == .msym 95) then some x else none
        | none => none) else none
    | [] => none
  let x := inner.getD b
  if indexed x && !isStatement (formulaOf 0 x) && (introOf ts).isNone then some x else none

/-- `$(a_n)$ converges to $L$`, `$a_n$ tends to $L$ as $n\to\infty$`, `$(a_n)$ has limit $L$`: `$a_n\to L$`. `$(a_n)$ and $(b_n)$ converge to $a$ and
$b$, respectively`, and sequences `converging to $a$ and $b$, respectively`: `$a_n\to a$ and $b_n\to b$`. A sequence `with limit $L$` is one
`converging to $L$`. -/
def limitStep (is : Items) : Step :=
  let p := posOf is
  let to (a l : List PTok) : Item := fm p (a ++ [⟨.cmd w!"to", p, true⟩] ++ l)
  -- (`s`, a formula `a_n\to L`, and after it `as $n\to\infty$`)
  let indexTends (s : List PTok) (r : Items) : Bool := match r with
    | .wd w _ :: .mt t :: _ => (w == w!"as" || w == w!"when") && (match splitTop (· == .cmd w!"to") (bodyOf s), bodyOf t with
      | some (a, _, _), [i, e, j] => e.tok == .cmd w!"to" && j.tok == .cmd w!"infty" && Math.isIndexLetter (symKey i) &&
          (List.range a.length).any fun k => [3, 5].any fun n => (termIndex [] (formulaOf 0 ((a.drop k).take n))).any (·.tok == i.tok)
      | _, _ => false)
    | _ => false
  let value (ts : List PTok) : Option (List PTok) :=
    if isStatement ts || (bodyOf ts).isEmpty || (introOf ts).isSome || (singles ts).any (·.length > 1) then none else some (bodyOf ts)
  let ends (r : Items) : Bool := r.isEmpty || r.head?.any (·.isIn [[44], [59], w!"and", w!"or", w!"but", w!"if", w!"iff", w!"then", w!"as", w!"when",
    w!"whenever", w!"unless", w!"for", w!"implies", w!"only", w!"provided"])
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := do
        let .mt s := i | none
        -- (`$a_n\to a$ as $n\to\infty$`: the index of the terms says it)
        if indexTends s rest then return acc.reverse ++ .mt s :: rest.drop 2
        -- (`$f(x)$ tends to $L$ as $x\to c$`: a formula in that letter)
        let a ← (termsOfSequence s).orElse fun _ => match rest.drop 3 with
          | .wd w _ :: .mt t :: _ => match bodyOf t with
            | x :: e :: _ :: _ => if w == w!"as" && e.tok == .cmd w!"to" && (letters s).contains (symKey x) && !isStatement s && (introOf s).isNone then some (bodyOf s) else none
            | _ => none
          | _ => none
        let before := acc.reverse
        if !subjectStarts true before then none
        -- (`the sequence $(a_n)$`)
        let before := match acc with
          | .wd n _ :: .wd t _ :: more => if t == w!"the" && (n == w!"sequence" || n == w!"sequences") then more.reverse else before
          | _ => before
        match after [ph!"converges to", ph!"tends to", ph!"has limit", ph!"has the limit"] rest with
        | some (.mt l :: r) => if ends r then some (before ++ [to a (← value l)] ++ r) else none
        | some _ => none
        | none => do
          let .wd w _ :: .mt s' :: r := rest | none
          let b ← termsOfSequence s'
          -- (`$(a_n)$ and $(b_n)$ converge to the same limit $L$`)
          if let some (.mt l :: r') := after [ph!"converge to the same limit", ph!"tend to the same limit", ph!"have the same limit"] r then
            if w != w!"and" || !ends r' then none
            return before ++ [to a (← value l)] ++ say p ph!"and" ++ [to b (← value l)] ++ r'
          let .mt l :: .wd w' _ :: .mt l' :: r ← after [ph!"converge to", ph!"tend to", ph!"have limits", ph!"have the limits"] r | none
          if w != w!"and" || w' != w!"and" then none
          let r ← after [ph!", respectively", ph!"respectively"] r
          if ends r then some (before ++ [to a (← value l)] ++ say p ph!"and" ++ [to b (← value l')] ++ r) else none
      match here with
      | some r => some r
      | none => go (i :: acc) rest
  -- (each statement of the sentence)
  let all := (List.range 4).foldl (fun is _ => (go [] is).getD is) is
  let formulas (r : Items) : Option (List (List PTok)) :=
    if r.all fun x => x.isM || x.isIn [[44], w!"and"] then some (r.filterMap fun x => match x with | .mt ts => some ts | _ => none) else none
  let pairs : Option Items := do
    let r ← after [ph!"let"] is
    let (subj, _, np) ← cut [ph!"be"] r
    let as ← (← formulas subj).mapM termsOfSequence
    let (np, _, r) ← cut [ph!"converging to", ph!"tending to", ph!"with limits", ph!"with the limits"] np
    let (r, _, []) ← cutLast [ph!", respectively", ph!"respectively"] r | none
    let ls ← (← formulas r).mapM value
    if as.length != ls.length || as.length < 2 then none
    let φs := (as.zip ls).map fun (a, l) => to a l
    let last := φs.length - 1
    some (say p ph!"let" ++ subj ++ say p ph!"be" ++ np ++ say p ph!"with" ++ (φs.zipIdx.map fun (φ, i) =>
      (if i == 0 then [] else if i == last then say p ph!"and" else say p ph!",") ++ [φ]).flatten)
  let words : Option Items := do
    let (a, _, r) ← cut [ph!"with limit", ph!"with the limit", ph!"whose limit is"] is
    let .mt l :: r := r | none
    let _ ← value l
    if !has [w!"sequence", w!"sequences"] a || !ends r then none
    some (a ++ say p ph!"converging to" ++ .mt l :: r)
  (if all == is then [] else [[all]]) ++ (pairs.toList ++ words.toList).map ([·])

/-- `Let $L$ be the limit of $(a_n)$.`, `let $a$ denote its limit` after a sentence about one sequence: `Let $L=\lim_{n\to\infty}a_n$.` -/
def limitName (c : Ctx) (is : Items) : Step := (do
  let r ← after [ph!"let"] is
  let (.mt l :: v :: r) := r | none
  let _ ← single l
  if !v.isIn [w!"be", w!"denote"] then none
  let s : List PTok ← match r with
    | [.wd t _, .wd m _, .wd o _, .mt s] => if t == w!"the" && m == w!"limit" && o == w!"of" then some s else none
    | [.wd t _, .wd m _] =>
      if t != w!"its" || m != w!"limit" then none else
      -- (`Let $(a_n)$ be a sequence with $a_n\ge0$ for all $n$.`: one sequence, whose limit it is)
      match (items (sentenceBody c.prev)).filterMap fun x => match x with | .mt ts => (sequenceLetter ts).map fun _ => ts | _ => none with
      | [s] => some s
      | _ => none
    | _ => none
  let _ ← sequenceLetter s
  let a ← termsOfSequence s
  let i ← (List.range a.length).findSome? fun k => [3, 5].findSome? fun n => termIndex [] (formulaOf 0 ((a.drop k).take n))
  let p := posOf is
  let t (k : Tok) : PTok := ⟨k, p, true⟩
  some [is.take 1 ++ [fm p (bodyOf l ++ [t (.msym 61), t (.cmd w!"lim"), t (.msym 95), t .lbrace, i, t (.cmd w!"to"), t (.cmd w!"infty"), t .rbrace] ++ a)]] : Option (List Items)).toList

/-- `$p$ divides $ab$ but not $a$`, `$n$ is divisible by $2$ but not by $4$`: a statement for each, `$p$ divides $ab$ and $p$ does not divide $a$`.
`$n$ is even but not divisible by $4$`: `$n$ is even and not divisible by $4$`. -/
def butNotStep (is : Items) : Step :=
  let links : List Codes := [w!"if", w!"iff", w!"only", w!"unless", w!"when", w!"whenever", w!"implies", w!"provided", w!"for", w!"or"]
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := do
        let .mt s := i | none
        let .wd v tv :: r := rest | none
        if isStatement s || !subjectStarts true acc.reverse then none
        let (a, w, r') ← cut [ph!", but not", ph!"but not", ph!"and not"] r
        if a.isEmpty || has (links ++ [[44], [59], w!"and", w!"but", w!"that", w!"which"]) a then none
        -- (`is not divisible by $2$ and not by $3$`: `not` stands before both. Not `is not even but not zero`)
        let denied := a.head?.any (·.key == w!"not")
        if denied && has [w!"but"] (say 0 w) then none
        let p := tv.pos
        let k := (r'.findIdx? fun x => x.isIn [[44], [59], w!"then", w!"and", w!"but"]).getD r'.length
        let (b, more) := (r'.take k, r'.drop k)
        if b.isEmpty || has links b || has links more then none
        let verb : Option (List Codes) := if v == w!"divides" then some ph!"does not divide" else if v == w!"contains" then some ph!"does not contain"
          else if v == w!"is" then some ph!"is not" else none
        let out (x : Items) : Items := acc.reverse ++ i :: .wd v tv :: a ++ say p ph!"and" ++ x ++ more
        match a, b with
        | [.mt _], [.mt y] => if v == w!"is" then none else some (out (i :: say p (← verb) ++ [.mt y]))
        | _, _ =>
          if v != w!"is" then none
          -- (`divisible by $2$ but not by $4$`: the words before the preposition once more)
          let pre := (if denied then a.drop 1 else a).takeWhile (!·.isM)
          match b, a.drop (if denied then pre.length + 1 else pre.length), pre.getLast? with
          | [.wd o _, .mt _], [.mt _], some o' => if o'.key == o then some (out (i :: say p ph!"is not" ++ pre.dropLast ++ b)) else none
          | _, _, _ => if b.head?.any (·.isM) || pre.length != a.length && b.length < 2 || b.head?.any (·.isIn goesOn) then none else some (out (say p ph!"not" ++ b))
      match here with
      | some r => some r
      | none => go (i :: acc) rest
  match go [] is with
  | some r => if r == is then [] else [[r]]
  | none => []

/-- `Let $n$ be an integer divisible by $2$ but not by $4$.`: the object with the first property, and the second one of it. -/
def objectButNot (is : Items) : Step := (do
  let .wd l tl :: .mt x :: .wd be tb :: r := is | none
  let (a, _, [.wd p tp, .mt y]) ← cut [ph!", but not", ph!"but not", ph!"and not"] r | none
  let (.mt _ :: .wd p' _ :: .wd adj ta :: np) := a.reverse | none
  if l != w!"let" || be != w!"be" || p' != p || np.length < 2 || (single x).isNone || has goesOn (np.reverse.drop 1) || goesOn.contains adj then none
  some [.wd l tl :: .mt x :: .wd be tb :: a, say tl.pos ph!"suppose that" ++ [.mt x] ++ say tl.pos ph!"is not" ++ [.wd adj ta, .wd p tp, .mt y]] : Option (List Items)).toList

/-- `$a,b$ and $c$`, `$a,b,$ and $c$`: the letters of one list, `$a,b,c$`. Not with `respectively`, where the lists say what belongs together. -/
def letterList (is : Items) : Step :=
  let one (ts : List PTok) : Bool := (listed ts).isSome && !(bodyOf ts).any fun t => isDots [t]
  let many (ts : List PTok) : Bool := one ts && (withTop 0 (bodyOf ts)).any fun (t, top) => top && t.tok == .msym 44
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, .mt a :: r =>
      let joined : Option Items := do
        let .mt b :: r' ← after [ph!", and", ph!"and"] r | none
        if !many a || !one b || many b then none
        some (acc.reverse ++ fm (posOf [.mt a]) (bodyOf a ++ [⟨.msym 44, posOf [.mt b], true⟩] ++ bodyOf b) :: r')
      match joined with
      | some s => some s
      | none => go (.mt a :: acc) r
    | acc, i :: r => go (i :: acc) r
  if has [w!"respectively", w!"resp"] is then [] else match go [] is with | some s => [[s]] | none => []

/-- `If $x\in A$ with $x>0$, then …`, `Suppose that $x,y\in A$ with $x<y$.`: a formula after `with`, behind a formula of a hypothesis, is one more
hypothesis. -/
def hypothesisWith (is : Items) : Step :=
  let states (i : Item) : Bool := match i with | .mt ts => isStatement ts | _ => false
  -- (what stands before the first formula, the last word first: `if`, `suppose that`, or a hypothesis and `and`)
  let rec opens : Items → Bool
    | [] => false
    | i :: r => if i.isIn [w!"and"] then (match r with | f :: r' => states f && opens r' | [] => false)
      else i.isIn [w!"if", w!"suppose", w!"assume", w!"whenever", w!"when"] || (i.isIn [w!"that"] && r.head?.any (·.isIn [w!"suppose", w!"assume"]))
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, a :: .wd w t :: g :: r =>
      let rest := r.takeWhile fun i => !i.isIn [[44], w!"then"]
      if w == w!"with" && states a && states g && opens acc && (r.isEmpty || r.head?.any (·.isIn [[44], w!"then", w!"and"])) && !has [w!"or"] rest then
        some (acc.reverse ++ a :: say t.pos ph!"and" ++ g :: r)
      else go (a :: acc) (.wd w t :: g :: r)
    | acc, i :: r => go (i :: acc) r
  match go [] is with | some s => [[s]] | none => []

/-- `Let $x$ be any real number.`, `Let $A$ and $B$ be arbitrary $n\times n$ matrices.`: the object of the noun; the word says that nothing more is
asked of it. -/
def arbitraryStep (is : Items) : Step := (do
  let (a, w, r) ← cut [ph!"be any", ph!"be an arbitrary", ph!"be arbitrary"] is
  let .wd l _ :: names := a | none
  if ![w!"let", w!"fix", w!"take"].contains l || names.isEmpty || !names.all (fun i => i.isM || i.isIn [[44], w!"and"]) then none
  let n ← r.head?
  if n.isIn [[44], w!"and", w!"with", w!"such", w!"but", w!"subject", w!"in"] then none
  let one : Bool := match names with | [.mt ts] => (single ts).isSome | _ => false
  let vowel : Bool := match n.key with | c :: _ => [97, 101, 105, 111, 117].contains c | [] => false
  let article : List Codes := if !one || w == ph!"be arbitrary" then [] else if vowel then [w!"an"] else [w!"a"]
  some [a ++ say (posOf r) (w!"be" :: article) ++ r] : Option (List Items)).toList

/-- `$A$, where $c$ is any real number`: `where $c$ is an arbitrary real number`. -/
def whereAnyStep (is : Items) : Step := (do
  let (a, w, r) ← cut [ph!"is any", ph!"are any"] is
  let names := a.reverse.takeWhile fun i => i.isM || i.isIn [[44], w!"and"]
  if !names.any (·.isM) || !(a.reverse.drop names.length).head?.any (·.key == w!"where") || !r.head?.any (fun i => !i.isM && !i.isIn [w!"of", w!"one", [44]]) then none
  some [a ++ say (posOf r) (if w == ph!"is any" then ph!"is an arbitrary" else ph!"are arbitrary") ++ r] : Option (List Items)).toList

/-- The set `D` of `D\setminus\{0\}`. -/
def withoutZero (d : List PTok) : Option (List PTok) := match d.reverse with
  | c :: z :: o :: s :: r =>
    if c.tok == .csym 125 && z.tok == .mnum 0 && o.tok == .csym 123 && !r.isEmpty &&
      [Tok.cmd w!"setminus", .cmd w!"smallsetminus", .cmd w!"backslash", .csym 92].contains s.tok then some r.reverse else none
  | _ => none

/-- `for all $x\in D\setminus\{0\}$`, `for every nonzero $x\in D$`, `Let $x\in D$ be nonzero.`: `$x\in D$ with $x\ne0$`. The condition stands behind the
list of ranges that the formula is one of; in a hypothesis it is one more hypothesis. -/
def nonzeroStep (is : Items) : Step :=
  let p := posOf is
  let t (k : Tok) : PTok := ⟨k, p, true⟩
  let quant : List Codes := [w!"every", w!"each", w!"all", w!"any"]
  let conditions (vs : List (List PTok)) : Items :=
    ((vs.map fun v => [fm p (v ++ [t (.cmd w!"neq"), t (.mnum 0)])]).intersperse (say p [w!"and"])).flatten
  -- (the further ranges of the list: `and $y\in E$`, `and all $t>0$`)
  let rec more : Nat → Items → Items × Items
    | 0, r => ([], r)
    | f + 1, r =>
      let sep := r.takeWhile fun i => i.key == [44] || i.isIn (w!"and" :: quant)
      match r.drop sep.length with
      | .mt ts :: r' =>
        if !has (w!"and" :: quant) sep || (introOf ts).isNone then ([], r) else
        let (m, rest) := more f r'
        (sep ++ .mt ts :: m, rest)
      | _ => ([], r)
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := do
        let .mt ts := i | none
        let (vs, 1, d) ← introOf ts | none
        let (word, acc) : Bool × Items := match acc with
          | .wd w _ :: r => if w == w!"nonzero" then (true, r) else if w == w!"zero" && starts [[45], w!"non"] r then (true, r.drop 2) else (false, acc)
          | _ => (false, acc)
        let be := after [ph!"be nonzero", ph!"be non - zero"] rest
        let bare := withoutZero d
        if !word && be.isNone && bare.isNone then none
        let b := bodyOf ts
        let x : Item := match bare with | some d' => fm (posOf [i]) (b.take (b.length - d.length) ++ d') | none => i
        -- (`there is a nonzero $x\in D$ …`)
        let acc := if word && acc.head?.any (·.isIn [w!"a"]) then acc.drop 1 else acc
        let opens := acc.dropWhile fun x => x.isM || x.isIn [[44], w!"and"]
        let front := (opens.head?.map (·.key)).getD []
        let thereIs : Bool := [w!"is", w!"exists", w!"exist", w!"are"].contains front && (opens.drop 1).head?.any (·.isIn [w!"there"])
        if be.isSome then
          if front != w!"let" || !(be.getD []).isEmpty then none
          some (acc.reverse ++ x :: say p [w!"with"] ++ conditions vs)
        else if thereIs || ([w!"let", w!"fix", w!"given", w!"take", w!"consider", w!"for", w!"some"] ++ quant).contains front then
          let (m, r) := more 4 rest
          let r := match r with
            | .wd w tw :: r' =>
              if w == w!"with" then .wd w tw :: conditions vs ++ say p [w!"and"] ++ r'
              else if w == w!"such" && r'.head?.any (·.isIn [w!"that"]) then .wd w tw :: r'.take 1 ++ conditions vs ++ say p [w!"and"] ++ r'.drop 1
              else say p [w!"with"] ++ conditions vs ++ r
            | _ => say p [w!"with"] ++ conditions vs ++ r
          some (acc.reverse ++ x :: m ++ r)
        else if [w!"if", w!"that", w!"suppose", w!"assume", w!"whenever", w!"when"].contains front && !has [w!"or"] rest &&
            (rest.isEmpty || rest.head?.any (·.isIn [[44], w!"then", w!"and"])) then
          some (acc.reverse ++ x :: say p [w!"and"] ++ conditions vs ++ rest)
        else none
      match here with
      | some r => some r
      | none => go (i :: acc) rest
  match go [] is with | some s => [[s]] | none => []

/-- `if $x$ is a real number such that $φ$`, `Every real number $x$ such that $φ$ satisfies $ψ$.`, `for every $n\times n$ matrix $A$ satisfying $φ$`: a
formula alone after `such that` or `satisfying` is one after `with`. -/
def suchFormulaStep (is : Items) : Step :=
  let rec go : Bool → Items → Items → Option Items
    | _, _, [] => none
    | on, acc, i :: rest =>
      let here : Option Items := do
        let r ← after [ph!"such that", ph!"satisfying"] (i :: rest)
        let .mt ts :: more := r | none
        if !on || !isStatement ts || !(more.isEmpty || more.head?.any fun x => x.isIn ([44] :: w!"then" :: verbWords)) then none
        some (acc.reverse ++ say i.pos ph!"with" ++ r)
      let on := if i.isIn [[44], [59], w!"there", w!"some", w!"exists", w!"exist", w!"then", w!"and", w!"or"] then false else
        on || i.isIn [w!"every", w!"each", w!"all", w!"any"] || (i.isIn [w!"a", w!"an"] && acc.head?.any (·.isIn [w!"fix", w!"consider"])) ||
          (i.isIn [w!"is", w!"are"] && has [w!"if", w!"whenever", w!"when", w!"suppose", w!"assume"] acc)
      match here with
      | some s => some s
      | none => go on (i :: acc) rest
  match go false [] is with | some s => [[s]] | none => []

/-- The signatures at the start of `r`, `$f\colon A\to B$ and $g\colon B\to C$`, the number of their functions, and what follows them. -/
def signatures : Nat → Items → Items × Nat × Items
  | 0, r => ([], 0, r)
  | f + 1, r => match r with
    | .mt ts :: r' => match introOf ts with
      | some (xs, 4, _) =>
        let sep := r'.takeWhile (·.isIn [[44], w!"and"])
        match signatures f (r'.drop sep.length) with
        | (s :: ss, n, rest) => if sep.isEmpty then ([.mt ts], xs.length, r') else (.mt ts :: sep ++ s :: ss, xs.length + n, rest)
        | _ => ([.mt ts], xs.length, r')
      | _ => ([], 0, r)
    | _ => ([], 0, r)

/-- Functions that are given by their signature alone get their noun. `For all $f\colon A\to B$ with $φ$`: `for every function $f\colon A\to B$ with $φ$`.
`Let $f,g\colon A\to B$ with $φ$.`: `Let $f,g\colon A\to B$ be functions with $φ$.` `… if $f\colon A\to B$ and $φ$`: `… if $f\colon A\to B$ is a function
and $φ$`. `There is $f\colon A\to B$ with $φ$.`: `There is a function $f\colon A\to B$ with $φ$.` -/
def signatureStep (is : Items) : Step :=
  let all := [w!"all", w!"any", w!"every", w!"each"]
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := do
        let (fs, n, r) := signatures 6 (i :: rest)
        if n == 0 then none
        let p := posOf (i :: rest)
        let word (k : Nat) : Codes := ((acc.drop k).head?.map (·.key)).getD []
        let sigs := (fs.filter (·.isM)).length
        -- (a formula after `such that` or `satisfying` is one after `with`)
        let such : Option Items := match r with
          | .wd w _ :: _ => if w == w!"with" then some r else
            (after [ph!"satisfying", ph!"such that"] r).map fun φ => if φ.head?.any (·.isM) then say p [w!"with"] ++ φ else r
          | _ => none
        let ends : Bool := r.isEmpty || r.head?.any (·.isIn [[44], [59], w!"then", w!"and"])
        if word 0 == w!"for" || (all.contains (word 0) && word 1 == w!"for") then
          let front := if word 0 == w!"for" then acc else acc.drop 1
          -- (`for all functions $f,g\colon A\to B$`, `for every function $f\colon A\to B$ and every function $g\colon B\to C$`)
          if sigs == 1 then some (front.reverse ++ say p (if n == 1 then ph!"every function" else ph!"all functions") ++ fs ++ such.getD r) else
          if sigs == n then some (front.reverse ++ fs.flatMap (fun x => if x.isM then say p ph!"every function" ++ [x] else [x]) ++ such.getD r) else none
        else if word 0 == w!"some" && word 1 == w!"for" && n == 1 then some (acc.reverse ++ say p [w!"function"] ++ fs ++ such.getD r)
        else if [w!"is", w!"exists"].contains (word 0) && word 1 == w!"there" && n == 1 then some (acc.reverse ++ say p ph!"a function" ++ fs ++ such.getD r)
        else if [w!"let", w!"fix"].contains (word 0) && n > 1 then such.map fun r => say p [w!"let"] ++ fs ++ say p ph!"be functions" ++ r
        else if [w!"if", w!"whenever", w!"when"].contains (word 0) || (word 0 == w!"that" && [w!"suppose", w!"assume"].contains (word 1)) then
          if such.isNone && !ends then none else
          some (acc.reverse ++ fs ++ say p (if n == 1 then ph!"is a function" else ph!"are functions") ++ such.getD r)
        else none
      match here with
      | some s => some s
      | none => go (i :: acc) rest
  match go [] is with | some s => [[s]] | none => []

/-- `Let $f\colon A\to B$, $f(x)=x^2$.`, `Consider the function $f\colon A\to B$, $x\mapsto x^2$.`: the formula after the signature is the value of the function,
`Let $f\colon A\to B$ be defined by $f(x)=x^2$.` Its variable has no meaning before (`avoid`): `$f(a)=1$` for a given `a` is a condition. -/
def signatureValue (avoid : List Codes) (is : Items) : Option Items := do
  let lead := is.takeWhile (!·.isM)
  if ![ph!"let", ph!"fix", ph!"consider", ph!"let us consider", ph!"we consider", ph!"consider the function", ph!"we consider the function",
    ph!"let us consider the function", ph!"consider the map", ph!"we consider the map", ph!"define", ph!"we define", ph!"define the function",
    ph!"we define the function"].contains (lead.map (·.key)) then none
  let .mt sig :: s :: r := is.drop lead.length | none
  let [.mt v] := (after [[w!"where"]] r).getD r | none
  -- (`Let $f\colon A\to B$ and $f(x)\coloneqq x^2$.`)
  if !(s.isIn [[44]] || (s.isIn [w!"and"] && v.any isDefSign)) then none
  let p := posOf [s]
  let ([x], 4, _) ← introOf sig | none
  let b := bodyOf v
  let defined (ts : List PTok) : Items := say p [w!"let"] ++ [.mt sig] ++ say p ph!"be defined by" ++ [fm p ts]
  match splitTop (· == .cmd w!"mapsto") b with
  | some (l, _, e) =>
    -- (`x\mapsto e`, `(x,y)\mapsto e`: `f(x)=e`, `f(x,y)=e`)
    let sym (c : Nat) : PTok := ⟨.msym c, p, true⟩
    let args := if l.head?.any (·.tok == .msym 40) then l else sym 40 :: l ++ [sym 41]
    if (defHead (x ++ args)).isNone then none
    some (defined (x ++ args ++ sym 61 :: e))
  | none =>
    let (l, e, _) ← splitTop isRelTok b
    if e.tok != .msym 61 && !isDefSign e then none
    -- (`f(x)`, `f(x,y)`: letters without a meaning)
    let h ← defHead l
    if h.args.isEmpty || h.name.map (·.tok) != x.map (·.tok) || h.args.any (fun t => avoid.contains (symKey ⟨t, 0, true⟩)) then none
    some (defined b)

/-- The sentence `toks` with the value of a function after its signature as its definition (`signatureValue`). -/
def valueDefined (avoid : List Codes) (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  match signatureValue avoid (items body) with
  | some s => flat s ++ toks.drop body.length
  | none => toks

/-- The symbol that a formula defines, `w` in `$w(x)=x^2$` and `$w_n\coloneqq n^2$`, and the letters of its argument and its index. `none`: another left side, such as
`$C^\top(u,v)$`, with all its letters. Also of a display of several rows. -/
def definedSymbol (ts : List PTok) : Option (Option DefHead × List Codes) := do
  let b := match bodyOf ts with
    | [] => (ts.drop 1).filter fun t => match t.tok with | .msym 38 => false | .ref .label _ => false | _ => true
    | b => b
  let (l, e, _) ← splitTop isRelTok b
  let own := match defHead l with
    | some h => (h.args.map fun a => symKey ⟨a, 0, true⟩) ++ lettersGo (h.sub.length + 1) h.sub
    | none => letters (formulaOf 0 l)
  if own.isEmpty || !(e.tok == .msym 61 || isDefSign e) then none else some (defHead l, own)

/-- The first definition by a formula: its subject, the formula and what follows it, `the weight of $x$`, `$w(x)=x^2$` and `, and its height is …`. -/
def definitionIn (is : Items) : Option (Items × List PTok × Items) := (List.range is.length).findSome? fun i => do
  let .mt ts :: r := (← after [ph!"is defined as", ph!"is defined by", ph!"is given by", ph!"is"] (is.drop i)) | none
  if (definedSymbol ts).isNone then none else some (is.take i, ts, r)

/-- The words `s` that a reading drops, without the phrases that say nothing of the letters `own` beside it: `for every copula $C$` where the reading `kept` has the same
words in front (`For a copula $C$, …`), and `for every real number $x$` where it says nothing of `x` but the definition. -/
def beyondKept (own : List Codes) (kept : Items) (s : Items) : Items :=
  let same (a b : Item) : Bool := match a, b with
    | .mt x, .mt y => (bodyOf x).map (·.tok) == (bodyOf y).map (·.tok)
    | .wd v _, .wd w _ => v == w
    | _, _ => false
  let silent : Bool := kept.all fun i => match i with | .mt ts => (definedSymbol ts).isSome || !(letters ts).any own.contains | _ => true
  let rec go : Nat → Items → Items
    | 0, s => s
    | f + 1, s =>
      let next : Option Items := (List.range s.length).findSome? fun j => do
        let .mt ts := (← s[j]?) | none
        if !(letters ts).any own.contains || isStatement ts || saysMore true (s.drop (j + 1)) then none
        let (k, ws) := phraseAt s j
        let ws := if opensObject ws then ws.drop 1 else ws
        if ws.isEmpty then none
        let said := ws ++ [.mt ts]
        let there : Bool := (List.range kept.length).any fun i =>
          let r := (kept.drop i).take said.length
          r.length == said.length && (r.zip said).all fun (a, b) => same a b
        if there || (silent && ws.all (·.isIn [w!"real", w!"number", w!"numbers"])) then some (s.take k ++ s.drop (j + 1)) else none
      match next with
      | some s' => go f s'
      | none => s
  go s.length s

/-- The definitions that follow about the same letters, `, and its height is $h(x)=2x$`, and the rest. -/
def sameObjects (own : List Codes) : Nat → Items → List (Items × List PTok) × Items
  | 0, r => ([], r)
  | f + 1, r =>
    let next : Option (Items × List PTok × Items) := do
      let (n, v, r') ← definitionIn (← after [ph!", and", ph!"; and", ph!"and", [[44]], [[59]]] r)
      let (_, ls) ← definedSymbol v
      if !n.head?.any (·.isIn [w!"its", w!"their", w!"the"]) || has [[44], w!"is", w!"are", w!"a", w!"an"] n || !(lettersIn n ++ ls).all own.contains ||
        saidOf (namesDistance n) own n then none
      some (n, v, r')
    match next with
    | some (n, v, r') => let (more, r'') := sameObjects own f r'; ((n, v) :: more, r'')
    | none => ([], r)

/-- `$w(x)=e$`, `$h(x)=e'$ and $k(x)=e''$` for the values of definitions. -/
def valueList (p : Nat) (vs : List (List PTok)) : Items := match vs.reverse with
  | [] => []
  | [v] => [.mt v]
  | v :: ws => ((ws.reverse.map fun w => [Item.mt w]).intersperse (say p [[44]])).flatten ++ say p ph!"and" ++ [.mt v]

/-- The letters of `$(u,v)$` and `$(u,v)\in[0,1]^2$`. -/
def pairLetters (ts : List PTok) : List Codes :=
  let b := bodyOf ts
  match (match splitTop isRelTok b with | some (l, _, _) => l | none => b) with
  | o :: r => if o.tok == .msym 40 && r.getLast?.any (·.tok == .msym 41) then ((lettersOf r.dropLast).getD []).map fun a => symKey ⟨a, 0, true⟩ else []
  | [] => []

/-- The letter `x` as the formula `ts` writes it that introduces it: `$x$` in `$x>1$`, `$(a_n)$` in `$(a_n)_{n\ge1}$`. -/
def letterIn (ts : List PTok) (x : Codes) : Option (List PTok) :=
  let b := bodyOf ts
  match mapName ts, sequenceLetter ts with
  | some f, _ => some f
  | none, some _ => some (b.take (b.findIdx (fun t => t.tok == .msym 41 || t.tok == .csym 125) + 1))
  | none, none => match b.find? (symKey · == x) with
    | some t => some [t]
    | none => (letterAt b).bind fun (k, r) => if k == x then some (b.take (b.length - r.length)) else none

/-- What is said of an object behind a comma or in parentheses, as its condition: `, where $x>1$,` and `($x>1$)` as `with $x>1$`. -/
def asCondition (r : Items) : Items :=
  let r := dropComma (dropCommaEnd r)
  let p := posOf r
  match r with
  | [o, .mt φ, c] => if o.key == [40] && c.key == [41] then say p ph!"with" ++ [.mt φ] else r
  | .wd w _ :: rest => if w != w!"where" then r else (match rest with | [.mt _] => say p ph!"with" | _ => say p ph!"such that") ++ rest
  | _ => r

/-- The objects of a phrase that counts them: `two integers $m$ and $n$` as `integers $m$ and $n$`, `a pair $(x,y)$ of real numbers` as `real numbers $x,y$`. -/
def uncounted (count : Nat) (obj : Items) : Option Items :=
  let p := posOf obj
  let obj := (after [ph!"any two", ph!"all two", ph!"each two", ph!"every two"] obj).elim obj fun r => say p ph!"two" ++ r
  let counted : List (List Codes × Nat) := [(ph!"two", 2), (ph!"both", 2), (ph!"a pair of", 2), (ph!"an ordered pair of", 2), (ph!"three", 3), (ph!"a triple of", 3), (ph!"four", 4)]
  match counted.find? fun (w, _) => starts w obj, obj with
  | some (w, n), _ => if n == count then some (obj.drop w.length) else none
  | none, a :: b :: .mt ts :: o :: r =>
    if a.key == w!"a" && b.isIn [w!"pair", w!"triple"] && o.key == w!"of" && !isStatement ts && !(pairLetters ts).isEmpty then
      let ns := r.takeWhile fun i => !i.isM && !i.isIn ([44] :: w!"such" :: w!"satisfying" :: w!"where" :: objectLinks)
      some (ns ++ [fm p ((bodyOf ts).drop 1).dropLast] ++ r.drop ns.length)
    else some obj
  | none, _ => some obj

/-- `The weight of a real number $x$ with $x>1$ is $w(x)=e$, and its height is $h(x)=e'$.`: `For a real number $x$ with $x>1$, the weight of $x$ is $w(x)=e$, and its
height is $h(x)=e'$.` Two objects, `the gap of real numbers $x<y$`: `For real numbers $x<y$, define $g(x,y)=e$.` `avoid`: the letters and the symbols in use;
`defining`: in a definition or in the running text. -/
def objectInFront (avoid : List Codes) (defining : Bool) (is : Items) : Option Items := do
  if !starts ph!"the" is then none
  let (s, v, r) ← definitionIn is
  let (h, own) ← definedSymbol v
  if (match h with | some h => avoid.contains h.key | none => !(defining || v.any isDefSign)) then none
  let c : Ctx := { avoid := avoid.filter (!own.contains ·) }
  let named (i : Item) : List Codes := match i with
    | .mt ts =>
      let ls := (introduces c ts ++ pairLetters ts).eraseDups
      -- (`$x\ne0$`)
      let ls := if ls.isEmpty then ((splitTop isRelTok (bodyOf ts)).bind fun (l, _, _) => single (formulaOf 0 l)).toList else ls
      if ls.all own.contains then ls else []
    | _ => []
  let j ← s.findIdx? fun i => !(named i).isEmpty
  let .mt t := (← s[j]?) | none
  let (k, ws) := phraseAt s j
  let obj := ws ++ s.drop j
  let all := (obj.flatMap named).eraseDups
  let x ← all.head?
  let apart := namesDistance s
  let said := saidOf apart own obj
  let (more, tail) := sameObjects own (r.length + 1) r
  -- (a letter in force stays what it is, also in `the integer $n$`)
  if ((ws.isEmpty || (s[k]?).any (·.isIn [w!"the"])) && all.any avoid.contains) || (if ws.isEmpty then !said || !(s[wordsAt s j - 1]?).any (·.isIn objectLinks) else k < 2) then none
  -- (`The weight of a real number $x$ is $w(x)=e$, provided that $x>1$.`: `For a real number $x$ with $x>1$, the weight of $x$ is $w(x)=e$.`)
  let given := !said && (dropComma tail).head?.any (·.isIn [w!"provided"])
  let provided : List PTok := match after [ph!"provided that", ph!"provided"] (dropComma tail) with
    | some [.mt φ] => if isStatement φ && (letters φ).all own.contains then φ else []
    | _ => []
  if given && (provided.isEmpty || all.length != 1 || !more.isEmpty) then none
  let tail := if given then [] else tail
  let p := posOf is
  let front (o : Items) : Items := say p ph!"for" ++ o ++ say p [[44]]
  -- (`the number of integers $n$ with …`: `n` is one of them, and no object)
  if all.length == 1 && !ws.isEmpty && !opensObject ws && ws.getLast?.any (fun i => (Grammar.DefForm.singular i.key).isSome) then none
  if all.length == 1 && !h.any (·.args.isEmpty) then
    let rest := s.drop (j + 1)
    -- (`the number of elements $x$ of a finite set $A$ with $x>1$`: a condition on `x`, not on `A`)
    let others := (lettersIn (s.take k)).filter (!own.contains ·)
    if (lettersIn rest).any others.contains then none
    -- (`the distance of a real number $x>1$ to $0$`: the name goes on, and says nothing of `x`)
    let ends (i : Nat) : Bool := match rest.drop i with
      | a :: b :: _ => (a.isIn [w!"to", w!"at", w!"from", w!"under", w!"by", w!"over", w!"along"] && !b.isIn [w!"least", w!"most"] && !(a.key == w!"from" && (has formObjects ws || saysMore apart (rest.drop i)))) ||
          (a.key == w!"with" && b.key == w!"respect")
      | _ => false
    let whole (a : Items) : Bool := match a with
      | [] => true
      | [.wd w _, .mt _] => [w!"in", w!"on"].contains w
      | .wd w _ :: ws => w == w!"of" && ws.all (!·.isM) && !has [w!"with", w!"such", w!"that", w!"which", w!"greater", w!"less"] ws
      | _ => false
    let i := ((List.range rest.length).find? fun i => ends i && whole (rest.take i)).getD rest.length
    if given && i != 0 then none
    let said := if given then say (posOf is) ph!"with" ++ [.mt provided] else asCondition (rest.take i)
    -- (`the weight of $x$ with $x>1$`, `the weight of $x$ in $[0,1]$`: of `$x>1$`, of `$x\in[0,1]$`)
    let o : Items := match (if ws.isEmpty then after [ph!"with", ph!"satisfying", ph!"such that", ph!"for which", ph!"in"] said else none) with
      | some [.mt φ] =>
        if starts ph!"in" said then (if isStatement φ then [.mt t] ++ said else [fm p (bodyOf t ++ [⟨.cmd w!"in", p, true⟩] ++ bodyOf φ)])
        else if named (.mt φ) == all then [.mt φ] else [.mt t] ++ said
      | _ => ws ++ [.mt t] ++ said
    some (front o ++ s.take k ++ [fm p (← letterIn t x)] ++ rest.drop i ++ say p ph!"is" ++ [.mt v] ++
      (more.flatMap fun (n, w) => say p ph!", and" ++ n ++ say p ph!"is" ++ [.mt w]) ++ tail)
  else
    if !(defining || v.any isDefSign) then none
    let o ← uncounted all.length obj
    -- (`from a real number $x$ to a real number $y$`: `a real number $x$ and a real number $y$`; behind the last object its condition)
    let ms := (List.range o.length).filter fun i => (o[i]?).any fun i => !(named i).isEmpty
    let joins (i : Nat) : Bool := (o[i]?).any (·.isIn [w!"to", w!"at"]) && ms.any fun m => i < m && wordsAt o m == i + 1
    let last := (ms.find? fun m => all.all ((o.take (m + 1)).flatMap named).contains).getD 0
    if given && last + 1 != o.length then none
    let objects := (o.take (last + 1)).zipIdx.flatMap fun (i, n) => if joins n then say i.pos ph!"and" else [i]
    some (front (objects ++ if given then say p ph!"with" ++ [.mt provided] else asCondition (o.drop (last + 1))) ++ say p ph!"define" ++ valueList p (v :: more.map (·.2)) ++ tail)

/-- `The height of $x$ is $h(x)=e$.` behind `For a real number $x>1$, the weight of $x$ is …`: about this `x`, `For a real number $x>1$, the height of $x$ is $h(x)=e$.`
`fronts`: the introductions of the definitions before it, the latest first. -/
def objectOfBefore (avoid : List Codes) (fronts : List (List PTok)) (is : Items) : Option Items := do
  if !starts ph!"the" is then none
  let (s, v, r) ← definitionIn is
  let (h, own) ← definedSymbol v
  let ls := lettersIn s
  if h.any (fun h => avoid.contains h.key) || ls.isEmpty || !ls.all own.contains || ls.any avoid.contains || nameSays [] own s then none
  let named (i : Item) : List Codes := match i with | .mt ts => introduces { avoid := [] } ts ++ pairLetters ts | _ => []
  let pre ← (fronts.map items).find? fun f => ls.any (f.flatMap named).contains
  let p := posOf is
  let (more, tail) := sameObjects own (r.length + 1) r
  let at_ (ts : List PTok) : List PTok := ts.map fun t => { t with pos := p }
  let front : Items := pre.map fun i => match i with | .wd w t => .wd w { t with pos := p } | .mt ts => .mt (at_ ts) | .ot t => .ot { t with pos := p }
  some (if ls.length == 1 && !h.any (·.args.isEmpty) then front ++ is else front ++ say p ph!"define" ++ valueList p (v :: more.map (·.2)) ++ tail)

/-- A definition with its objects in front (`objectInFront`, `objectOfBefore`). The words that lead to it say nothing of it: `Moreover, the weight of …`. -/
def definedInFront (avoid : List Codes) (defining : Bool) (fronts : List (List PTok)) (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  let is := (after [ph!"moreover", ph!"furthermore", ph!"similarly", ph!"likewise", ph!"finally", ph!"also", ph!"then", ph!"here"] is).elim is dropComma
  match (objectInFront avoid defining is).orElse fun _ => objectOfBefore avoid fronts is with
  | some is' => flat is' ++ toks.drop body.length
  | none => toks

/-- `If A or B, we have C`, `If A or B, then we have C`: `If A or B, then C`. -/
def thenWeHaveStep (is : Items) : Step := (do
  if !is.head?.any (·.isIn [w!"if"]) then none
  let (a, _, r) ← cut [ph!", then we have that", ph!", then we have", ph!", we have that", ph!", we have"] is
  if has [w!"then", w!"we", [59]] a || !startsClause r then none
  some [a ++ say (posOf r) ph!", then" ++ r] : Option (List Items)).toList

/-- `all $x\in A$ are positive`, `all $n>3$ have …`, `all $x\in A$ satisfy …`: `every $x\in A$ is positive`. With one letter: `all $x,y\in A$ are coprime` is
about pairs. Not with a verb that may be about all of them together (`all $x\in S$ commute`, `all $x\in S$ generate $G$`). -/
def allOneStep (is : Items) : Step :=
  let one' (v : Codes) : Option Codes :=
    if v == w!"are" then some w!"is" else
    if [w!"have", w!"satisfy", w!"belong", w!"lie", w!"divide", w!"exceed", w!"vanish", w!"equal"].contains v then (verbForms.find? (·.2 == v)).map (·.1) else none
  let starts' (acc : Items) : Bool := match acc with
    | [] => true
    | i :: _ => i.isIn [w!"that", w!"then", w!"if", w!"and", w!"or", w!"hence", w!"thus", w!"so", w!"suppose", w!"assume", w!"when", w!"whenever", [44], [58]]
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: r => match i, r with
      | .wd a ta, .mt ts :: .wd v tv :: r' =>
        let one : Bool := match introOf ts with | some ([_], _, _) => true | _ => false
        match one' v with
        | some v' =>
          if a == w!"all" && one && starts' acc then some (acc.reverse ++ say ta.pos ph!"every" ++ .mt ts :: say tv.pos [v'] ++ r')
          else go (i :: acc) r
        | none => go (i :: acc) r
      | _, _ => go (i :: acc) r
  ((go [] is).toList).map ([·])

/-- `the set of all real numbers $x$ such that $x>1$ and $x<3$`: `the set of all $x\in\mathbb{R}$ such that …`. With an adjective, `the set of all positive
integers $n$ such that …`, this is a condition too. -/
def numberSetStep (is : Items) : Step := (do
  let k ← (List.range is.length).find? fun k => (is[k]?).any (·.key == w!"set") && (is[k + 1]?).any (·.key == w!"of")
  let r := is.drop (k + 2)
  let r := if r.head?.any (·.key == w!"all") then r.drop 1 else r
  let nouns : List (List Codes × Codes × Codes) := [(ph!"real numbers", w!"R", []), (ph!"integers", w!"Z", []), (ph!"rational numbers", w!"Q", []),
    (ph!"positive integers", w!"Z", w!"positive"), (ph!"negative integers", w!"Z", w!"negative"), (ph!"even integers", w!"Z", w!"even"), (ph!"odd integers", w!"Z", w!"odd"),
    (ph!"primes", w!"Z", w!"prime"), (ph!"prime numbers", w!"Z", w!"prime"), (ph!"positive real numbers", w!"R", w!"positive"), (ph!"negative real numbers", w!"R", w!"negative")]
  let (ws, set, adj) ← nouns.find? fun (ws, _, _) => starts ws r
  let .mt ts :: r' := r.drop ws.length | none
  let _ ← single ts
  let cond ← after [ph!"such that", ph!"with", ph!"satisfying", ph!"for which"] r'
  if !startsClause cond || (!adj.isEmpty && has [w!"or"] cond) then none
  let p := posOf r
  let t (x : Tok) : PTok := ⟨x, p, true⟩
  let c ← match set with | [c] => some c | _ => none
  some [is.take (k + 2) ++ say p ph!"all" ++ [fm p (bodyOf ts ++ [t (.cmd w!"in"), t (.cmd w!"mathbb"), t .lbrace, t (.mvar c), t .rbrace])] ++ say p ph!"such that" ++
    (if adj.isEmpty then [] else .mt ts :: say p [w!"is", adj, w!"and"]) ++ cond] : Option (List Items)).toList

/-- `$n$ is neither prime nor even`, `a number that is neither prime nor even`: `is not prime and not even`. Of several objects (`$a$ and $b$ are neither
prime nor even`) with the subject once more, `$a$ and $b$ are not prime and $a$ and $b$ are not even`. So `are not prime and not even`, and `is not prime or not even`. -/
def deniedEachStep (is : Items) : Step := (do
  let ends (i : Item) : Bool := i.isIn ([44] :: w!"and" :: w!"or" :: predicateEnds) || (match i with | .ot t => t.tok != .punct 45 | _ => false)
  let copula (i : Item) : Bool := i.isIn [w!"is", w!"are"]
  let k ← (List.range is.length).find? fun k => k > 0 && (is[k]?).any copula && (is[k + 1]?).any (·.isIn [w!"neither", w!"not"])
  let verb ← is[k]?
  let neither := (is[k + 1]?).any (·.key == w!"neither")
  let r := is.drop (k + 2)
  let p := verb.pos
  let first := r.takeWhile fun i => !ends i && !(neither && i.key == w!"nor")
  let r1 := r.drop first.length
  -- the further predicates, each behind `nor`, or behind `and not` or `or not`
  let rec more : Nat → Items → List Items × Bool × Items
    | 0, r => ([], false, r)
    | f + 1, r =>
      let next : Option (Bool × Items) := if neither then (after [ph!"nor", ph!", nor"] r).map (false, ·) else
        ((after [ph!"and not"] r).map (false, ·)).orElse fun _ => (after [ph!"or not"] r).map (true, ·)
      match next with
      | some (disj, r') =>
        let m := r'.takeWhile fun i => !ends i && !(neither && i.key == w!"nor")
        if m.isEmpty then ([], false, r) else
        let (ms, d, rest) := more f (r'.drop m.length)
        (m :: ms, disj || d, rest)
      | none => ([], false, r)
  let (ms, disj, rest) := more 4 r1
  if first.isEmpty || ms.isEmpty || (rest.head?).any (·.isIn [w!"or"]) then none
  let members := first :: ms
  let join : Items := say p (if disj then ph!"or" else ph!"and")
  let relative := (is[k - 1]?).any (·.isIn [w!"that", w!"which"])
  let same : Option Items := if !neither && !disj then none else
    some (is.take (k + 1) ++ ((members.map fun m => say p ph!"not" ++ m).intersperse join).flatten ++ rest)
  -- the subject: a formula, or several of them
  let object (i : Item) : Bool := match i with | .mt ts => !isStatement ts | _ => false
  let subj := if verb.key == w!"is" then ((is.take k).getLast?.toList.filter object) else
    ((is.take k).reverse.takeWhile fun i => object i || i.isIn [[44], w!"and"]).reverse.dropWhile fun i => !i.isM
  let again : Option Items := if relative || subj.isEmpty || !subjectStarts (subj.length == 1) (is.take (k - subj.length)) then none else
    some (is.take (k - subj.length) ++ ((members.map fun m => subj ++ [verb] ++ say p ph!"not" ++ m).intersperse join).flatten ++ rest)
  let out := same.toList ++ again.toList
  if out.isEmpty then none else some (out.map ([·])) : Option Step).getD []

/-- `the number of all primes`: `the number of primes`. `the number of integers $k$ that satisfy $0<k<5$`: `… with $0<k<5$`. -/
def numberOfStep (is : Items) : Step := (do
  let (a, w, r) ← cut [ph!"the number of"] is
  let r' := (after [ph!"all"] r).getD r
  let np := r'.takeWhile fun i => !i.isIn ([[44], [59]] ++ goesOn ++ verbWords)
  let cond := r'.drop np.length
  let cond := match after [ph!"that satisfy"] cond with
    | some (.mt φ :: more) => if isStatement φ && np.getLast?.any (·.isM) then say (posOf cond) ph!"with" ++ .mt φ :: more else cond
    | _ => cond
  some [a ++ say (posOf r) w ++ np ++ cond] : Option (List Items)).toList

/-- `A, where $m$ denotes the smallest integer $k$ with $k>3$.`, `A, where $S$ is the set of …`: `Let $m$ be the smallest integer …`, and then `A`.
The letter is new. -/
def whereObject (c : Ctx) (is : Items) : Step := (do
  if !(c.inResult || c.inProof) then none
  let (a, _, r) ← cutLast [ph!", where"] is
  let .mt x :: .wd v _ :: .wd t the :: np := r | none
  let m ← single x
  let object : Bool := np.head?.any (·.isIn Grammar.superlatives) || starts ph!"number of" np || starts ph!"set of" np
  if ![w!"is", w!"denotes"].contains v || t != w!"the" || !object || has [[44], [59], w!"where"] np || c.avoid.contains m || !(lettersIn a).contains m then none
  let p := posOf r
  some [say p ph!"let" ++ [.mt x] ++ say p ph!"be" ++ .wd t the :: np, a] : Option (List Items)).toList

/-- `Let $C>0$ be a constant.`, `Fix an absolute constant $C>0$.`, `Let $c$ and $C$ be positive constants.`: constants are real numbers, where the text has no elements of
another type. So is `a parameter $\lambda>0$`, with a range. Not a letter of functions or of integers (`Let $f$ be a constant.`, `Let $n$ be a constant.`), nor `a constant function`. -/
def constantStep (c : Ctx) (is : Items) : Step :=
  if c.types then [] else
  let signs : List Codes := [w!"positive", w!"negative", w!"nonnegative", w!"nonpositive", w!"nonzero", w!"rational", w!"irrational"]
  let idle : List Codes := [w!"absolute", w!"universal", w!"numerical", w!"fixed", w!"real", w!"finite", w!"arbitrary"]
  let named (ts : List PTok) : List Codes := match headLetters ts with
    | [] => letters (formulaOf 0 ((bodyOf ts).takeWhile (!isRelTok ·.tok)))
    | ls => ls
  let one (k : Nat) : Option Items := do
    let i ← is[k]?
    let many := i.isIn [w!"constants", w!"parameters"]
    if !many && !i.isIn [w!"constant", w!"parameter"] then none
    let words := ((is.take k).reverse.takeWhile (·.isIn (signs ++ idle))).reverse
    let front := is.take (k - words.length)
    let rest := is.drop (k + 1)
    let opens : List Codes := if many then [w!"be", w!"are", w!"all", w!"some", w!"no", w!"two", w!"three", w!"exist", w!"for"]
      else [w!"a", w!"an", w!"every", w!"each", w!"any", w!"some", w!"no", w!"one"]
    if !front.getLast?.any (·.isIn opens) then none
    if !(rest.isEmpty || rest.head?.any fun x => x.isM || x.isIn [[44], [59], w!"and", w!"or", w!"with", w!"such", w!"that", w!"which", w!"satisfying", w!"so", w!"then",
        w!"depending", w!"independent", w!"for", w!"if", w!"we"]) then none
    -- (the letters that the words are about, behind the noun or before the verb)
    let subject : List (List PTok) := match rest with
      | .mt ts :: _ => [ts]
      | _ => (((if many then front else front.dropLast).reverse.dropWhile (·.isIn [w!"be", w!"is", w!"are"])).takeWhile fun x =>
          x.isM || x.isIn [[44], w!"and", w!"both"]).filterMap fun x => match x with | .mt ts => some ts | _ => none
    let ls := subject.flatMap named
    if ls.isEmpty || ls.any fun v => Flex.functionLetter v || Math.isIndexLetter v then none
    if i.isIn [w!"parameter", w!"parameters"] && !subject.all isStatement then none
    let kept := words.filter (·.isIn signs)
    let front := if front.getLast?.any (·.isIn [w!"an"]) && !kept.head?.any (·.isIn [w!"irrational"]) then front.dropLast ++ say i.pos [w!"a"] else front
    some (front ++ kept ++ say i.pos (if many then ph!"real numbers" else ph!"real number") ++ rest)
  match (List.range is.length).findSome? one with
  | some r => [[r]]
  | none => []

/-- The finding about `For all $n\ge1$ we have $a_n\le C$ for some constant $C$.`: a constant can be one number for all `n`, or a number for each. Not behind a range over
other objects (`every continuous function $f$ on $[0,1]$ satisfies $|f|\le C$ for some constant $C$`), nor where the words say what it depends on. -/
def unclearConstant (toks : List PTok) : Option Unclear := do
  let is := items (sentenceBody toks)
  let idle : List Codes := [w!"positive", w!"negative", w!"nonnegative", w!"nonpositive", w!"nonzero", w!"rational", w!"irrational", w!"absolute", w!"universal", w!"numerical",
    w!"fixed", w!"real", w!"finite", w!"arbitrary"]
  let k ← (List.range is.length).find? fun k => starts ph!"for some" (is.drop k) &&
    (((is.drop k).drop 2).dropWhile (·.isIn idle)).head?.any (·.isIn [w!"constant", w!"constants"])
  let tail := is.drop k
  let .mt cs ← tail.find? (·.isM) | none
  if has [w!"depending", w!"depends", w!"independent", w!"dependent"] tail then none
  -- (the clause in front of it)
  let front := is.take k
  let clause := (front.reverse.takeWhile fun i => !i.isIn [w!"then", [59], w!"so", w!"hence", w!"thus", w!"therefore", w!"implies", w!"such"]).reverse
  let kinds : List Codes := [w!"number", w!"numbers", w!"integer", w!"integers", w!"prime", w!"primes", w!"index", w!"indices"]
  let behind : List Codes := [w!"of", w!"in", w!"on", w!"with", w!"from", w!"that", w!"satisfies", w!"we"]
  let overNumbers (j : Nat) : Bool := match clause.drop j with
    | q :: rest => q.isIn [w!"every", w!"each", w!"all", w!"any"] && (match rest with
      | .mt ts :: _ => ((letters ts).head?).any fun v => !functionLetter v && (match v with | [x] => 97 ≤ x | _ => true)
      | _ => (rest.takeWhile fun i => !i.isM && !i.isIn behind).any (·.isIn kinds))
    | [] => false
  if !(List.range clause.length).any overNumbers then none
  let c := w!"$" ++ ((letters cs).headD w!"C") ++ w!"$"
  some ⟨w!"behind a range, `for some constant " ++ c ++ w!"` can mean one constant for all of its values or a number for each: write `there is a constant " ++ c ++
      w!" such that … for all $n$`, or `for every $n$ there is a real number " ++ c ++ w!" such that …`", []⟩

/-- The finding about a condition behind a condition which says that its letter is large, `$a_1<2$ whenever $a_n<1$ if $n$ is sufficiently large`: it can be a part of the condition
before it, `whenever $a_n<1$ for all sufficiently large $n$`, or a condition of the whole sentence. Only for a letter that nothing else introduces, and that the statement does not name.
`defining`: the first `if` of a definition is none of these conditions, `called tame if $a_n<1$ if $n$ is sufficiently large`. -/
def unclearLarge (defining : Bool) (known : List Codes) (is : Items) : Option Unclear :=
  let last : List (List Codes) := [ph!"if", ph!"whenever", ph!"when", ph!"provided that", ph!"provided", ph!"as long as"]
  let words := last ++ [ph!"unless", ph!"iff"]
  let sizes : List (List Codes) := [ph!"sufficiently large", ph!"sufficiently small", ph!"large enough", ph!"small enough"]
  let conditionAt (is : Items) : Option Nat :=
    (List.range is.length).find? fun j => j > 0 && words.any (starts · (is.drop j)) && !(is[j - 1]?).any (·.isIn [w!"only", w!"even", w!"and", w!"or"])
  (List.range is.length).findSome? fun k => do
    let .mt ts :: r := (← after last (is.drop k)) | none
    let r ← after [ph!"is"] r
    if !sizes.any (starts · r) || !(r[2]?).all (·.isIn [[44], [59]]) then none
    let front := ((is.take k).reverse.takeWhile (!·.isIn [w!"then", [59], [58], w!"so", w!"hence", w!"thus", w!"therefore"])).reverse
    let front := match defining, conditionAt front with | true, some j => front.drop (j + 1) | _, _ => front
    let j ← conditionAt front
    let cond := front.drop (j + 1)
    let v ← (headLetters ts).find? fun v => !known.contains v && (lettersIn cond).contains v && !(lettersIn (front.take j)).contains v
    if has [w!"for", w!"every", w!"all", w!"each", w!"any"] cond then none
    let x := w!"$" ++ v ++ w!"$"
    some ⟨w!"the condition on " ++ x ++ w!" at the end can be a part of the condition before it, or one of the whole sentence: write `for all sufficiently large " ++ x ++
      w!"` behind the condition ($a_1<2$ whenever $a_n<1$ for all sufficiently large $n$), or put it first (If $n$ is sufficiently large, then …)", []⟩

/-- The finding about two phrases behind a statement, `$f(x)\le C$ for all $x$, for some $C>0$.` and `$f(x)\le C$ for a suitable $C>0$ for all $x$.`: taken in this order, they say that
there is such a `C` for each `x`, and mostly one for all of them is meant. `$f(x)\le C$ for all $x$ for some $C>0$` without the comma is one `C` for all `x`. Not where one phrase names
the letter of the other one (`for all $x$, for some $y>x$`). -/
def unclearOrder (defining : Bool) (known : List Codes) (toks : List PTok) : Option Unclear := (unclearLarge defining known (items (sentenceBody toks))).orElse fun _ => do
  let is := items (sentenceBody toks)
  if (is.filter (·.key == w!"for")).isEmpty || !has [w!"some", w!"suitable", w!"certain", w!"least", w!"a", w!"an"] is then none
  let ends : List Codes := [[44], [59], w!"for", w!"if", w!"iff", w!"whenever", w!"when", w!"unless", w!"provided", w!"then", w!"we", w!"there", w!"it", w!"so", w!"hence", w!"thus",
    w!"therefore", w!"because", w!"since", w!"where", w!"while", w!"whereas", w!"but", w!"or"]
  let phrase (k : Nat) : Items := (is.drop k).take 1 ++ (is.drop (k + 1)).takeWhile (!·.isIn ends)
  let firstOf (q : Items) : List PTok := match q.find? (·.isM) with | some (.mt ts) => ts | _ => []
  -- (the letters that a phrase introduces)
  let own (q : Items) : List Codes := (headLetters (firstOf q) ++ (phraseNames q).map (·.1)).eraseDups
  let some_ (q : Items) : Bool := [ph!"for some", ph!"for a suitable", ph!"for suitable", ph!"for a certain", ph!"for certain", ph!"for at least one"].any (starts · q)
  let article (q : Items) : Bool := (starts ph!"for a" q || starts ph!"for an" q) && !some_ q &&
    !has [w!"arbitrary", w!"given", w!"fixed", w!"general", w!"generic"] (q.takeWhile (!·.isM))
  let all_ (q : Items) : Bool := q.head?.any (·.key == w!"for") &&
    ((q[1]?).any (·.isIn [w!"all", w!"every", w!"each", w!"any", w!"sufficiently", w!"large", w!"small", w!"infinitely"]) ||
      (bareRange (q.drop 1) && (headLetters (firstOf q)).any (!known.contains ·)))
  let condition (q : Items) : Bool := q.head?.any (·.isIn [w!"if", w!"whenever", w!"when", w!"provided"])
  (List.range is.length).findSome? fun k => do
    if k == 0 || !(is[k]?).any (·.isIn [w!"for", w!"if", w!"whenever", w!"when", w!"provided"]) || (is[k - 1]?).any (·.isIn [w!"and", w!"or", w!"but", w!"that", w!"have"]) then none
    let p := phrase k
    -- (`for some $C>0$ and for all $x$`: one `C`)
    if !p.any (·.isM) || p.getLast?.any (·.key == w!"and") then none
    let j := k + p.length
    let comma : Bool := (is[j]?).any (·.key == [44])
    let l := if comma then j + 1 else j
    if !(is[l]?).any (·.key == w!"for") then none
    let q := phrase l
    -- (`…, for all $x>0$ we have …`: in front of a statement of its own)
    if (is[l + q.length]?).any (·.isIn [w!"we", w!"there", w!"it"]) then none
    let (x, c) ← if comma && (all_ p && (some_ q || article q) || condition p && article q) then some (p, q) else if some_ p && all_ q then some (q, p) else none
    -- (the statement in front of both names their letters, and neither of them names one of the other)
    let front := lettersIn ((is.take k).reverse.takeWhile (!·.isIn [w!"then", [59], [58], w!"so", w!"hence", w!"thus", w!"therefore"]))
    let xs := if condition x then lettersIn x else own x
    let cs := own c
    let v ← xs.find? front.contains
    let u ← cs.find? front.contains
    if (lettersIn x).any cs.contains || (lettersIn c).any xs.contains then none
    let x := w!"$" ++ v ++ w!"$"
    let c := w!"$" ++ u ++ w!"$"
    some ⟨w!"the two phrases behind the statement do not say whether there is one " ++ c ++ w!" for all " ++ x ++ w!", or one for each " ++ x ++ w!": write `there is " ++ c ++
      w!" such that … for all " ++ x ++ w!"`, or put the range first (For every " ++ x ++ w!" there is " ++ c ++ w!" such that …)", []⟩

/-- The finding about `Suppose that for a real number $c$ we have $f(c)=0$.`: in a condition, a phrase with `a` in front of a statement can mean one such object or
each of them. In front of a claim (`For a real number $c$ we have $c^2\ge0$.`) it means each. Not `for an arbitrary …`, which means each, nor `for a certain …`,
which means one. -/
def unclearIndefinite (toks : List PTok) : Option Unclear := do
  let is := items (sentenceBody toks)
  let known : List Codes := [w!"arbitrary", w!"arbitrarily", w!"certain", w!"suitable", w!"particular", w!"unique", w!"single"]
  let supposed : List Codes := [w!"suppose", w!"assume", w!"supposing", w!"assuming"]
  let conditions : List Codes := [w!"if", w!"whenever", w!"when", w!"provided"]
  let claims : List Codes := [w!"then", w!"so", w!"hence", w!"thus", w!"therefore"]
  let comma (i : Item) : Bool := i.key == [44]
  -- (whether a statement that begins at the piece `k` belongs to a condition)
  let conditional (k : Nat) : Bool :=
    let left := (is.take k).reverse
    let parted := left.head?.any comma
    match if parted then left.drop 1 else left with
    | [] => false
    | i :: l =>
      -- (`Let $n$ be an integer, where for an integer $k$ we have $n=2k$.`)
      i.isIn (supposed ++ conditions ++ [w!"where", w!"with", w!"satisfying"]) || (i.isIn [w!"that"] && l.head?.any (·.isIn (supposed ++ [w!"such", w!"provided", w!"property"]))) ||
      -- (`Suppose that $f$ is continuous, and that for a real number $c$ …`)
      ((parted || i.isIn [w!"and", w!"or", w!"but", w!"that"]) &&
        let between := left.takeWhile fun j => !j.isIn (supposed ++ conditions ++ claims ++ [w!"such"])
        match (left.drop between.length).head? with
        | some o => o.isIn supposed || (!o.isIn claims && (!between.any comma || (o.isIn conditions && has [w!"then"] (is.drop k))))
        | none => false)
  let k ← (List.range is.length).find? fun k =>
    let r := is.drop k
    (starts ph!"for a" r || starts ph!"for an" r) && conditional k && !(r.drop 2).head?.any (·.isIn known) &&
      match (r.drop 2).dropWhile fun i => i matches .wd .. with
      | .mt ts :: _ :: _ => !(letters ts).isEmpty
      | _ => false
  let r := is.drop k
  let q := (((r.drop 2).takeWhile fun i => i matches .wd ..).map (·.key)).foldl (fun s w => s ++ w ++ w!" ") []
  let said : Codes := w!"for " ++ ((r.drop 1).head?.map (·.key)).getD w!"a" ++ if q.isEmpty then [] else w!" " ++ q.dropLast
  some ⟨w!"in a condition, `" ++ said ++ w!" …` can mean one such object or each of them: write `for some …` or `for every …`",
    [flat (is.take (k + 1) ++ say (posOf r) [w!"every"] ++ r.drop 2) ++ [period (posOf is)]]⟩

/-- The steps for a phrase that may stand in every sentence. -/
def phraseSteps (c : Ctx) (is : Items) : Step := dividingStep is ++ constantStep c is ++ whereObject c is ++ numberOfStep is ++ letterList is ++ allOneStep is ++ arbitraryStep is ++ whereAnyStep is ++ nonzeroStep is ++ hypothesisWith is ++ suchFormulaStep is ++ signatureStep is ++ ((signatureValue c.avoid is).toList.map ([·])) ++ thenWeHaveStep is ++ determinerStep c is ++ monotoneStep is ++ shorterStep c is ++ eachVerbStep is ++ sameSubjectStep is ++ objectButNot is ++ limitStep is ++ limitName c is ++ numberSetStep is ++ deniedEachStep is ++ butNotStep is ++ strictStep is ++ vanishStep is ++ vanishAtStep is ++ equivStep is ++ numberPredicate is ++ onStep c is ++ setOffStep is ++ distinctStep is ++ distinctCondition is ++ countStep is ++ jointStep is ++ differentStep is ++ disjointStep is ++ unequalPair c is ++ indexStep c is ++ termsStep c is ++ togetherStep c is ++
  betweenStep is ++ graphStep is ++ setInWords c is ++ valueBehind is ++ nounBefore is ++ nounsBeforeList is ++ memberStep is ++ numberStep is ++ subsetStep is ++ containsStep c is ++ innerComma is

/-- `there is an $i$ with $x_i>0$`: `there is $i$ with …`. -/
def letterArticle (is : Items) : Step :=
  let rec go : Items → Items → Option Items
    | _, [] => none
    | acc, i :: rest =>
      let here : Option Items := do
        let q ← [ph!"there is an", ph!"there is a", ph!"there exists an", ph!"there exists a"].find? fun q => starts q (i :: rest)
        let r := (i :: rest).drop q.length
        let .mt ts :: .wd w _ :: _ := r | none
        if (single ts).isNone || ![w!"with", w!"such", w!"for"].contains w then none
        some (acc.reverse ++ (i :: rest).take (q.length - 1) ++ r)
      match here with
      | some r => some r
      | none => go (i :: acc) rest
  match go [] is with | some r => [[r]] | none => []

/-- `For all $x$, we have $φ$.`, `For every $i$, the number $x_i$ is positive.`: `$φ$ for all $x$`, where the text gives the letters
without a domain and the statement has no other binder. -/
def bareFront (is : Items) : Step := (do
  let (pre, b) : Items × Items := match after [ph!"suppose that", ph!"assume that"] is with
    | some r => (say (posOf is) ph!"suppose that", r)
    | none => ([], (after [ph!"then"] is).getD is)
  let (q, out) ← quantifiedFor.find? fun e => starts e.1 b
  let .mt ts :: c :: r := b.drop q.length | none
  if !c.isIn [[44]] || (singles ts).isNone then none
  let r := (after [ph!"we have that", ph!"we have", ph!"it holds that", ph!"one has"] r).getD r
  if r.isEmpty || r.any (fun x => x.isIn [[44], [59], w!"for", w!"if", w!"then", w!"when", w!"whenever", w!"there", w!"some", w!"every", w!"each", w!"all",
    w!"any", w!"no", w!"where", w!"with", w!"such", w!"let", w!"or"]) then none
  some [pre ++ r ++ say (posOf b) out ++ [.mt ts]] : Option (List Items)).toList

/-! ### All steps -/

/-- Whether the sentence defines something: its words are then more than their meaning. -/
def defines (is : Items) : Bool := has [w!"called", w!"call", w!"say", w!"said", w!"define", w!"defined", w!"denote", w!"denoted", w!"denotes",
  w!"write", w!"termed", w!"named"] is

/-- Whether the tokens of a sentence define something, in words or with `\coloneqq`. -/
def definesSomething (toks : List PTok) : Bool := toks.any isDefSign || defines (items toks)

/-- `for all $x>1$` in front of `that is, $B$`, where the range takes a letter of the text again and `$B$` names it: `$B$` holds for this range too
(`$x^2>1$ for all $x>1$, that is, $x^2-1>0$`). -/
def rangeTaken (avoid : List Codes) (a r : Items) : Option Items := do
  let (_, _, y) ← cutLast [ph!"for"] (front 4 a).2
  let q := say (posOf y) ph!"for" ++ y
  if has [w!"some"] y || has [w!"for"] r || !startsClause r then none
  let short : List Codes := match y.getLast? with
    | some (.mt ts) => if y.length > 6 || y.dropLast.any (·.isM) || (y.length == 1 && !isStatement ts) then [] else headLetters ts
    | _ => []
  -- (`for all real numbers $x$ with $x>1$`)
  let vs := if short.isEmpty && overAll q && !has [[44], [59]] y then (sayings q).map (·.1) else short
  if vs.any fun v => avoid.contains v && (lettersIn r).contains v then some q else none

/-- A statement with `$A$ is equivalent to $B$, which is equivalent to $C$` as `$A$ if and only if $B$, and $B$ if and only if $C$`. An error: an
explanation behind two joined statements whose words do not say what it speaks of, with the words before it and what it says. `avoid`: the letters in
force. -/
def chained (avoid : List Codes) : Nat → Items → Except (Codes × Items × Items) Items
  | 0, b => .ok b
  | f + 1, b =>
    match (List.range b.length).findSome? fun i => if i > 0 && startsClause (b.take i) then (explanation (b.drop i)).map ((b.take i, ·)) else none with
    | none => .ok b
    | some (a, how, r) =>
      let p := posOf r
      -- (what the explanation says, up to the next one)
      let r1 := match (List.range r.length).find? fun j => j > 0 && (explanation (r.drop j)).isSome with | some j => r.take j | none => r
      let linked := (lastJoined r1).isSome
      let said := a.any fun i => match i with | .mt ts => isStatement ts | _ => false
      -- (`$A$, which is equivalent to $B$, if and only if $C$`)
      let broken := (cut ((iffWords ++ [ph!"implies"]).map ([44] :: ·)) r1).isSome
      -- (the range is one of what the explanation says, and not of what follows it: `$A$ for all $x>1$, that is, $B$, and $C$`)
      let own := match cutClause r1 with | some (x, _, _) => x | none => r1
      let ranged : Items := if (lastJoined own).isSome then b else match rangeTaken avoid a own with
        | some q => dropCommaEnd a ++ say p ph!", and" ++ own ++ q ++ r.drop own.length
        | none => b
      match how, lastJoined a with
      | .same _, some j =>
        if hasCondition a || linked || !startsClause j.last || !startsClause r1 || has [w!"or", w!"and"] j.first || has [w!"or", w!"and"] j.last then
          .error (unclearExplained, a, r)
        else (chained avoid f (j.last ++ say p ph!"if and only if" ++ r)).map fun rest =>
          (if j.standard then a else j.first ++ say p ph!"if and only if" ++ j.last) ++ say p ph!", and" ++ rest
      | .same inserted, none =>
        if hasCondition a || (has [w!"equivalent"] a && said) then .error (unclearExplained, a, r)
        else if linked && (inserted || broken) then .error (unclearInserted, a, r) else .ok ranged
      | .again, joined =>
        -- (`$A$ whenever $B$, that is, $C$`)
        if !ownForce r && (conditionAtEnd (front 4 a).2).isSome && !has [w!"if", w!"iff", w!"whenever", w!"when", w!"unless", w!"provided"] r then
          .error (unclearThatIs, a, r)
        else if joined.isSome then (if (cut (iffWords ++ conditionWords) a).isSome || linked then .ok b else .error (unclearExplained, a, r))
        else if has [w!"equivalent"] a && said && !linked then .error (unclearExplained, a, r) else .ok ranged
      | .drawn, some _ => .error (unclearExplained, a, r)
      | .drawn, none => if hasCondition a || (has [w!"equivalent"] a && said) then .error (unclearExplained, a, r) else .ok ranged

/-- The finding about `$A$ implies $B$, hence $C$`: `$C$` may be drawn under the condition `$A$` or from the implication itself. -/
def unclearImplied (toks : List PTok) : Option Unclear := do
  let (pre, b, _) := leadOf (items (sentenceBody toks))
  let (a, _, r) ← cut drawnLinks b
  if (cut (conditionWords ++ iffWords ++ [ph!"unless", ph!"for"]) r).isSome || !startsClause r || hasCondition a then none
  -- (`$A$ and $B$ imply $C$, so $D$`)
  let several : Option Items := (cutLast [ph!"imply that", ph!"imply"] a).bind fun (x, _, y) => if startsClause x && startsClause y then some x else none
  let first ← several.orElse fun _ => (lastJoined a).bind fun j => if j.same then none else some j.first
  if !(lettersIn first).any (lettersIn r).contains then none
  some ⟨w!"the condition may also be one of the consequence: put it first (If $A$, then $B$, and hence $C$), or give the consequence a sentence of its own ($A$ implies $B$. Hence $C$)",
    [pre ++ a, pre ++ r].map fun is => flat is ++ [period (posOf is)]⟩

/-- A claim with `chained` at its statement, or the finding about the words that explain it. -/
def explained (avoid : List Codes) (toks : List PTok) : Except Unclear (List PTok) :=
  let body := sentenceBody toks
  let is := items body
  if defines is || is.head?.any (·.isIn [w!"let", w!"suppose", w!"assume", w!"fix", w!"define", w!"set"]) then .ok toks else
  let (pre, b) := front 4 is
  match chained avoid 8 b with
  | .ok b' => .ok (if b' == b then toks else flat (pre ++ b') ++ toks.drop body.length)
  | .error (msg, a, r) => .error ⟨msg, [flat (pre ++ a) ++ [period (posOf b)], flat (pre ++ r) ++ [period (posOf b)]]⟩

/-- Whether an `or` stands behind the last `either` of a sentence. A step that parts the two loses what `either` joins (`either A if B or C`). -/
def eitherWhole (is : Items) : Bool := match is.reverse.findIdx? (·.isIn [w!"either"]) with
  | some i => has [w!"or"] (is.drop (is.length - i))
  | none => true

/-- `Let $x>0$, then $x^2>0$.`, `Assume $x>0$; then $x^2>0$.`, `With $m\coloneqq\frac{a+b}2$ we have $a<m$.`: the assumption or the definition ends in front of the
statement, so these are two sentences. Not behind an `if`, to which the `then` belongs, and not in the running text, where a letter of a sentence of its own stands for what
follows too. -/
def thenSentence (c : Ctx) (is : Items) : Option (List Items) := do
  if !(c.inResult || c.inProof) then none
  -- (`With $m\coloneqq\frac{a+b}2$ we have $a<m$.`)
  if let .wd w _ :: .mt ts :: r := is then
    if w == w!"with" && ts.any (·.tok == .cmd w!"coloneqq") && !r.isEmpty then
      let r := if r.head?.any (·.isIn [[44]]) then r.drop 1 else r
      return ← if startsClause r then some [say (posOf is) ph!"set" ++ is.drop 1 |>.take 2, r] else none
  let ends : List Codes ← if is.head?.any (·.isIn [w!"let", w!"fix"]) then some [[44], [59]]
    else if is.head?.any (·.isIn [w!"suppose", w!"assume"]) then some [[59]] else none
  let i ← (List.range is.length).find? fun i => i ≥ 2 && (is[i]?).any (·.isIn ends) && (is[i + 1]?).any (·.isIn [w!"then"])
  if (is.take i).any (·.isIn [w!"if", w!"when", w!"whenever", w!"unless", w!"provided", w!"since", w!"because", w!"as", w!"first"]) then none
  some [is.take i, is.drop (i + 1)]

/-- The letters that a definition shows as arguments or as an index, `x` of `$f(x)=x^2$` and `n` of `$a_n=\frac1n$`, and its left side. -/
def shownIn (i : Item) : Option (List PTok × List Codes) := match i with
  | .mt ts => do
    let (l, e, _) ← splitTop isRelTok (bodyOf ts)
    let h ← defHead l
    if e.tok != .msym 61 && e.tok != .cmd w!"coloneqq" then none
    some (l, letters (formulaOf 0 (h.args.map fun t => ⟨t, 0, true⟩)) ++ letters (formulaOf 0 h.sub))
  | _ => none

/-- A bound `b` behind definitions, on an argument that each of them shows, or (`byIndex`) an index (`front`: the words of the sentence before the bound, `v` its first one): the
words in front of the definitions, the definitions, and the letters of the bound. -/
def definedOn (byIndex : Bool) (v : Item) (front : Items) (b : List PTok) : Option (Items × Items × List Codes) := do
  if !v.isIn [w!"let", w!"set", w!"put", w!"define"] then none
  let front := front.reverse
  let front' := if front.head?.any (·.isIn [w!"where", w!"with"]) then front.drop 1 else front
  let front' := if front'.head?.any (·.isIn [[44]]) then front'.drop 1 else front'
  if front'.length == front.length then none
  -- (`x>0`, `x,y\ge1`, `0<x<1`)
  let order : List Tok := [.msym 60, .msym 62, .cmd w!"le", .cmd w!"leq", .cmd w!"ge", .cmd w!"geq", .cmd w!"ne", .cmd w!"neq"]
  if !((bodyOf b).filter (isRelTok ·.tok)).all (order.contains ·.tok) then none
  let s ← match chainTerms 3 (bodyOf b) with | [s, _] => some s | [_, s, _] => some s | _ => none
  let vs := letters (formulaOf 0 s)
  if vs.isEmpty || s.length + 1 != 2 * vs.length || (s.filter (·.tok == .msym 44)).length + 1 != vs.length then none
  -- (`$f(x)=x^2$`, `$f(x)=x^2$, $g(x)=x+1$`, `$f(x)=x^2$ and $g(x)=x+1$`)
  let link (i : Item) : Bool := i.isIn [[44], w!"and"]
  let shows (i : Item) : Bool := match i with
    | .mt ts => (do
      let (l, e, _) ← splitTop isRelTok (bodyOf ts)
      let h ← defHead l
      let as := letters (formulaOf 0 (h.args.map fun t => ⟨t, 0, true⟩)) ++ if byIndex then letters (formulaOf 0 h.sub) else []
      some ((e.tok == .msym 61 || e.tok == .cmd w!"coloneqq") && vs.all as.contains) : Option Bool).getD false
    | _ => false
  if !front'.head?.any shows then none
  let back := (front'.takeWhile fun i => shows i || link i).reverse
  let first := (front'.drop back.length).reverse
  if !first.isEmpty && !(v.isIn [w!"let"] && back.head?.any link && first.all fun i => i.isM || link i) then none
  some (first, back.dropWhile link, vs)

/-- `Let $f(x)=x^2$, $x>0$, and $a=2$.`: the first bound of the sentence with definitions in front of it and other objects behind it: the range, the sentences, and the left side of a
definition behind the range that shows its letter too and has no bound of its own, as `$g(x)=x+1$` in `Let $f(x)=x^2$, $x>0$, and $g(x)=x+1$.` The words do not say whether the
range is meant for it. (An empty one: another bound on the letter, `$x>0$, and $x<1$`, which is no object of its own.) -/
def rangeInside (is : Items) : Option (List PTok × List Items × Option (List PTok)) := do
  let v :: r := is | none
  (List.range (r.length - 1)).findSome? fun j => do
    let .mt b ← r[j]? | none
    let (first, defs, vs) ← definedOn true v (r.take j) b
    let behind := r.drop (j + 1)
    if !behind.head?.any (·.isIn [[44], w!"and"]) then none
    let rest := behind.dropWhile (·.isIn [[44], w!"and"])
    -- (`…, $x>0$, and let $y>1$`: a clause of its own; `$x>0$, $y>1$`: numbers)
    let .mt _ ← rest.head? | none
    let bounds (i : Item) : Bool := match i with | .mt ts => (shownIn i).isNone && (lettersIn [.mt ts]).any vs.contains | _ => false
    let other : Option (List PTok) := if rest.head?.any bounds then some [] else (List.range rest.length).findSome? fun k => do
      let (l, ls) ← (rest[k]?).bind shownIn
      if ls.any vs.contains && !(rest.drop (k + 1)).any bounds then some l else none
    let p := posOf is
    some (b, (if first.isEmpty then [] else [v :: first]) ++
      [(if first.isEmpty then [v] else say p ph!"let") ++ defs ++ say p ph!"for" ++ [.mt b], say p ph!"let" ++ [.mt b], say p ph!"let" ++ rest], other)

/-- `Let $f(x)=x^2$, $x>0$.`, `Set $f(x)=x^2$, where $0<x<1$.`: a bound behind definitions, on an argument that each of them shows, is their range, and the sentences behind them
may speak of such a number (`Then $f(x)>0$.`): `Let $f(x)=x^2$ for $x>0$. Let $x>0$.` In `Let $f(x)=x^2$ and $x>0$.` the number is an object of its own. What stands in front
of the definitions, as in `Let $a>0$ and $f(x)=ax^2$, $x>0$.`, comes first. -/
def rangeOfDefs (is : Items) : Option (List Items) := do
  if let some (_, parts, other) := rangeInside is then return if other.isSome then [] else parts
  let v :: r := is | none
  let .mt b ← r.getLast? | none
  let (first, defs, _) ← definedOn false v r.dropLast b
  let p := posOf is
  some ((if first.isEmpty then [] else [v :: first]) ++
    [(if first.isEmpty then [v] else say p ph!"let") ++ defs ++ say p ph!"for" ++ [.mt b], say p ph!"let" ++ [.mt b]])

/-- The sentences that one step gives, for each step that a sentence has. The steps that only leave
out words come first. -/
def steps (c : Ctx) (toks : List PTok) : List (List (List PTok)) :=
  -- (`$A$ if and only if $B$, which is equivalent to $C$`)
  let whole : Except Unclear (List PTok) := if c.defining || !(c.inResult || c.inProof) then .ok toks else explained c.avoid toks
  match whole with
  | .error _ => []
  | .ok linked =>
  if linked != toks then [[linked]] else
  let body := sentenceBody toks
  let is := items body
  let pos := posOf is
  let sentence (s : Items) : List PTok := flat s ++ [period pos]
  let refuted : Step := if c.defining || !(c.inResult || c.inProof) then [] else absurdStep is
  let refuting : Step := if c.defining || !(c.inResult || c.inProof) then [] else match contradictionStep c is with
    | [] => refuted
    | v => v
  -- (`Moreover, $A$ or $B$, that is, $C$.`: the words that only open a claim come off before its parts are looked at)
  let opened : Option Items := if c.defining || !(c.inResult || c.inProof) || !refuting.isEmpty || defines is || assumes is || starts ph!"let" is then none else
    (afterOpening is).filter fun r => !r.isEmpty && !starts ph!"let" r
  if let some r := opened then [[sentence r]] else
  let known : Step :=
    if !refuting.isEmpty then refuting else
    if let some two := thenSentence c is <|> rangeOfDefs is then (if two.isEmpty then [] else [two]) else
    -- (`Let $(a_n)$ be …, and let $L$ denote its limit.`: two sentences)
    if defines is then (if c.defining then definitionSteps c is else []) ++ (if starts ph!"let" is then verbStep is else []) else
    (if c.defining then definitionSteps c is else []) ++
    match is with
    | .wd w _ :: r =>
      if w == w!"let" && !starts ph!"let us" is then
        (match verbStep is, sharedStep is with
        | [], some s => s
        | v, some _ => v
        | v, none => v ++ letStep c r ++ severalStep is ++ mapsLet is ++ chainStep c is ++ orderStep c is) else
      let hyp := considerStep c is ++ verbStep is ++ supposeStep c is ++ (if starts ph!"suppose" is || starts ph!"assume" is then dividesStep is ++ bothZeroStep is else [])
      if !hyp.isEmpty || starts ph!"suppose" is || starts ph!"assume" is then cleanStep is ++ hyp else
      signatureToLet c is ++ claim is
    | _ => if c.inResult || c.inProof then claim is else []
  let known := if !refuting.isEmpty then known else (if defines is then [] else ownWhereStep is ++ whereFirst c toks) ++ phraseSteps c is ++ relativeStep is ++ (rangeWithConditions c.avoid false is).toList.map ([·]) ++ apposedCondition c is ++ conditionList is ++ letterArticle is ++ (if defines is then [] else bareFront is) ++ known ++ subjectStep c is
  let known := if !refuted.isEmpty then known else match thatIsStep is with
    | [] => if (unclearRestatement (c.defining || !(c.inResult || c.inProof)) toks).isSome then [] else restatedStep c is ++ known ++ restatedAlone c is
    | v => v
  let whole (v : List Items) : Bool := !eitherWhole is || v.all eitherWhole
  let own := (((known ++ recursionAlone c is ++ sequenceAlone c is).map (setFirst c)).filter fun v => v != [is] && v.all (!·.isEmpty) && whole v).map (·.map sentence)
  let recursion := (recursionStep c is ++ sequenceAlone c is).flatMap fun v => Flex.definitionForms c.avoid (v.flatMap sentence)
  if defines is then own ++ recursion else
  own ++ recursion ++
    -- (in a proof not behind words like `We show that`: the steps have taken away those that say nothing)
    (if c.inResult || (c.inProof && (afterLead statementLeads body).isNone) then Flex.statementForms c.avoid toks else Flex.hypothesisForms body).filter
      fun v => whole (v.map (items ∘ sentenceBody))
where
  -- (a sentence of a definition or of the running text says what a word means, or what the letters are: no step
  -- makes a claim of it)
  claim (is : Items) : Step := if c.defining || !(c.inResult || c.inProof) then cleanStep is else statement is
  statement (is : Items) : Step :=
    let (pre, b) := front 4 is
    let clean := match tooStep pre b with | [] => cleanStep is | v => v
    if !clean.isEmpty then clean else
    let ofEquality := equalityCases c false pre b
    if ofEquality.any (·.1) then
      -- (`The inequality $φ$ holds, with equality if and only if $x=1$, provided that $x\ge1$.`: the words around the inequality first)
      (match (ofEquality.map (·.2)).getD [] with | [] => weHave pre b ++ holdsStep pre b | v => v) else
    previousStep c is ++ becauseStep pre b ++ fromStep pre b ++ whichStep pre b ++ reasonStep c pre b ++ equivalentTo c pre b ++ shapeStep is ++ enumStep c pre b ++ dividesStep is ++ bothZeroStep is ++ attainsStep pre b ++ onlyStep c pre b ++ sequenceLimit c pre b ++ valueStep pre b ++ identicallyStep c pre b ++ solutionsStep c pre b ++ equalitySentence c pre b ++ (ofEquality.map (·.2)).getD [] ++ soIsStep pre b ++ soDoesStep pre b ++ noneStep pre b ++ weHave pre b ++ holdsStep pre b ++
    consequenceStep c pre b ++ quantifiedClauseStep c pre b ++ equivalentStep pre b ++ bothStep pre b ++ appositionStep c pre b ++ writtenStep c pre b ++ whereStep c pre b ++
    innerQuantifier c pre b ++ butNotEvery is ++ noStep c pre b ++ someStep c pre b ++ thatStep c pre b ++ everyStep c pre b ++ everyListStep c pre b ++ allStep c pre b ++ conditionStep c pre b ++ knownSuchThat c is ++ leadingCondition is ++ binderComma is ++ pronounStep is ++ iffBinder c pre b ++ iffStep c pre b ++ trailingBinder c pre b ++ conditionBinder c pre b ++
    introductionStep c is ++ operationStep c is ++ genericStep c is ++ frontToLet c is ++ thenFor is ++ eachTermStep pre b ++ eachStep pre b

/-! ### `We write $f(x)=x^2$ for $x\in\mathbb{R}$.`

`We write $A$ for $B$` gives the formula `B` a shorter name. A definition with a range has the same words, `We write $f(x)=x^2$ for $x\in\mathbb{R}$.`: the formula in front
is an equation, and the one behind `for` says of a letter of it which values it has. It is read as `We set $f(x)=x^2$ for $x\in\mathbb{R}$.` -/

/-- The two sides of an equation that can define something, `f(x)=x^2`, `f(x)\coloneqq x^2`, `f(x):=x^2`: one sign of equality outside the brackets and no other
relation. -/
def definingSides (b : List PTok) : Option (List PTok × List PTok) := do
  let (l, e, r) ← splitTop isRelTok b
  if !(e.tok == .msym 61 || e.tok == .cmd w!"coloneqq") || r.isEmpty || hasTopRel r then none
  let l := if l.getLast?.any (·.tok == .msym 58) then l.dropLast else l
  if l.isEmpty then none else some (l, r)

/-- The letters of which a formula says in which set or between which bounds they are, `x,y\in A`, `(x,y)\in A`, `n\ge1`, `0<x<1`, `|x|<1`, and what stands around them. -/
def rangedLetters (ts : List PTok) : Option (List Codes × List PTok) := do
  let rel (t : Tok) : Bool := isBound t || t == .msym 61 || [w!"in", w!"subseteq", w!"subset", w!"ne", w!"neq"].any (t == .cmd ·)
  let bar (t : PTok) : Bool := t.tok == .msym 124 || t.tok == .csym 124 || [w!"vert", w!"lvert", w!"rvert", w!"Vert", w!"lVert", w!"rVert"].any (t.tok == .cmd ·)
  let names (l : List PTok) : Option (List Codes) :=
    listedIn (if (l.head?.any (·.tok == .msym 40) && l.getLast?.any (·.tok == .msym 41)) || (l.length > 2 && l.head?.any bar && l.getLast?.any bar) then (l.drop 1).dropLast else l)
  let (l, e, r) ← splitTop isRelTok (bodyOf ts)
  if !rel e.tok then none
  match names l with
  | some vs => if vs.isEmpty then none else some (vs, r)
  | none =>
    let (m, more, ok) := match splitTop isRelTok r with
      | some (m, e', r') => (m, r', rel e'.tok)
      | none => (r, [], true)
    if !ok then none
    let vs ← names m
    if vs.isEmpty then none else some (vs, l ++ more)

/-- Words that say of what kind an object is, in front of its letter or behind it: `for every real number $x$`, `for $x$ real`. -/
def rangeKinds : List Codes := [w!"all", w!"every", w!"each", w!"any", w!"a", w!"an", w!"arbitrary", w!"given", w!"fixed", w!"real", w!"complex", w!"rational", w!"irrational",
  w!"natural", w!"integral", w!"positive", w!"negative", w!"nonnegative", w!"nonpositive", w!"nonzero", w!"odd", w!"even", w!"large", w!"small", w!"sufficiently", w!"number", w!"numbers",
  w!"integer", w!"integers", w!"prime", w!"primes", w!"continuous", w!"differentiable", w!"measurable", w!"integrable", w!"bounded", w!"finite", w!"infinite", w!"nonempty", w!"open",
  w!"closed", w!"convex", w!"square", w!"symmetric", w!"function", w!"functions", w!"map", w!"maps", w!"set", w!"sets", w!"subset", w!"subsets", w!"sequence", w!"sequences", w!"vector",
  w!"vectors", w!"matrix", w!"matrices", w!"point", w!"points", w!"element", w!"elements", w!"pair", w!"pairs", w!"permutation", w!"permutations", w!"graph", w!"graphs", w!"group",
  w!"groups", w!"polynomial", w!"polynomials"]

/-- Whether an equation with the sides `l` and `r` is a definition for the letters `vs` that a range `q` gives values: `l` applies something to one of them, or is a sign or a mark
on it. Not `$x=y$ for $x\in y$`, `$f(x)=y$ for $(x,y)\in f$` and `$y=x^2$ for $x\in A$`: there the letter alone, the function and the value are not defined. -/
def definesFor (vs : List Codes) (q : List PTok) (words : Bool) (l r : List PTok) : Bool :=
  let ls (ts : List PTok) : List Codes := letters (formulaOf 0 ts)
  let one (ts : List PTok) : Option Codes := match letterAt ts with | some (k, []) => some k | _ => none
  let shown := ls l
  vs.any (fun v => shown.contains v || (ls r).contains v) && (one l).isNone &&
  (match one r with
    | some k => shown.contains k || !(words || vs.contains k)
    | none => true) &&
  (match letterAt l with
    | some (h, _) => vs.contains h || !(letters q).contains h
    | none => true)

/-- Whether a sign between two letters is an operation without a meaning of its own: `Set $x\oplus y=x+y+1$ for $x,y\in\mathbb{R}$.` gives it one for the numbers of the range. -/
def isOwnOperation (t : Tok) : Bool := match t with
  | .cmd n => Math.opSyms.contains n || [w!"oplus", w!"otimes", w!"circ", w!"sqcup", w!"sqcap"].contains n
  | _ => false

/-- Whether the left side is a mark on a letter or a sign around or between letters, in the place of a name: `1` for `x^+` and `x^*`, `2` for `\bar x`, `x_+`, `[x]`, `(x)_+`,
`\langle x,y\rangle`, `|x|` and `x\oplus y`, `0` for all others. -/
def markedSide (vs : List Codes) (l : List PTok) : Nat :=
  let l := l.filter fun t => t.tok != .cmd w!"left" && t.tok != .cmd w!"right"
  let sign (g : List PTok) : Bool := !g.isEmpty && g.all fun t => t.tok == .lbrace || t.tok == .rbrace || (symKey t).isEmpty && (match t.tok with
    | .msym c => [42, 43, 45].contains c
    | _ => false) || (match t.tok with | .cmd n => [w!"ast", w!"star", w!"circ", w!"perp", w!"dagger", w!"prime", w!"bullet", w!"sharp", w!"flat", w!"times"].contains n | _ => false)
  match letterAt l with
  | some (k, t :: rest) =>
    let operation : Bool := t.tok == .msym 42 || isOwnOperation t.tok || [w!"wedge", w!"vee", w!"ast", w!"cdot", w!"times", w!"triangle"].any (t.tok == .cmd ·)
    let other : Bool := match letterAt rest with | some (k', []) => k' != k && vs.contains k' | _ => false
    if !vs.contains k then 0 else if operation && other then 2 else if !sign rest then 0 else if t.tok == .msym 94 then 1 else if t.tok == .msym 95 then 2 else 0
  | some _ => 0
  | none => match l with
    | h :: rest =>
      let accents : List Codes := [w!"bar", w!"overline", w!"underline", w!"hat", w!"widehat", w!"tilde", w!"widetilde", w!"dot", w!"ddot", w!"check", w!"breve", w!"vec"]
      let opens : List Tok := [.msym 40, .msym 91, .msym 124, .csym 124, .csym 123, .cmd w!"langle", .cmd w!"lvert", .cmd w!"lVert", .cmd w!"vert", .cmd w!"Vert"]
      let closes : List Tok := [.msym 41, .msym 93, .msym 124, .csym 124, .csym 125, .cmd w!"rangle", .cmd w!"rvert", .cmd w!"rVert", .cmd w!"vert", .cmd w!"Vert"]
      let named (g : List PTok) : Bool := (listedIn (g.filter fun t => t.tok != .lbrace && t.tok != .rbrace)).any fun ks => !ks.isEmpty && ks.all vs.contains
      if (match h.tok with | .cmd n => accents.contains n | _ => false) then (if named rest then 2 else 0) else
      if !opens.contains h.tok then 0 else
      let inside := rest.takeWhile fun t => !closes.contains t.tok
      let behind := (rest.drop inside.length).drop 1
      if rest.length == inside.length || !named inside then 0 else
      match behind with
      | [] => 2
      | t :: g => if (t.tok == .msym 94 || t.tok == .msym 95) && sign g then 2 else 0
    | [] => 0

/-- `A^c=\mathbb{R}\setminus A`: the mark for the complement of a set, with the sides `l` and `r`. -/
def complementMark (l r : List PTok) : Bool :=
  let bare (ts : List PTok) : List Tok := (ts.map fun (t : PTok) => t.tok).filter fun t => t != .lbrace && t != .rbrace
  match letterAt l, (bare r).reverse with
  | some (_, m), a :: s :: _ :: _ => (s == .cmd w!"setminus" || s == .cmd w!"backslash") && (bare l).head? == some a && (match bare m with
      | [.msym 94, .mvar c] => c == 99 || c == 67
      | [.msym 94, .cmd n] => n == w!"complement"
      | [.msym 94, .cmd f, .mvar c] => [w!"mathrm", w!"mathsf", w!"rm", w!"textup", w!"text"].contains f && (c == 99 || c == 67)
      | _ => false)
  | _, _ => false

/-- `\{x\}=x-\lfloor x\rfloor`: the braces for the fractional part, with the sides `l` and `r`. -/
def fractionMark (l r : List PTok) : Bool :=
  let bare := (l.map fun (t : PTok) => t.tok).filter fun t => ![Tok.lbrace, .rbrace, .cmd w!"left", .cmd w!"right"].contains t
  bare.length == 3 && bare.head? == some (.csym 123) && bare.getLast? == some (.csym 125) && r.any (·.tok == .cmd w!"lfloor")

/-- The function that a mark on a letter or a sign around letters stands for, where a definition says for which objects it is made, `\operatorname{bar}(x)` for `\bar x`: its name and
its arguments. -/
def markName (l : List PTok) : Option (Codes × List PTok) :=
  let l := l.filter fun t => t.tok != .cmd w!"left" && t.tok != .cmd w!"right"
  let first (x : Tok) : Bool := l.head?.any (·.tok == x)
  let last (x : Tok) : Bool := l.getLast?.any (·.tok == x)
  let within (o c : Tok) (g : List PTok) : List PTok := if g.head?.any (·.tok == o) && g.getLast?.any (·.tok == c) then (g.drop 1).dropLast else g
  let accents : List Codes := [w!"bar", w!"overline", w!"underline", w!"hat", w!"widehat", w!"tilde", w!"widetilde", w!"check", w!"breve"]
  let index : List (Tok × Codes) := [(.msym 43, w!"subplus"), (.msym 45, w!"subminus"), (.msym 42, w!"subast"), (.cmd w!"circ", w!"subcirc")]
  match accents.find? fun n => first (.cmd n) with
  | some n => some (n, within .lbrace .rbrace (l.drop 1))
  | none =>
    if first (.cmd w!"langle") && last (.cmd w!"rangle") then some (w!"angle", (l.drop 1).dropLast) else
    if first (.msym 91) && last (.msym 93) then some (w!"bracket", (l.drop 1).dropLast) else
    if l.any (·.tok == .cmd w!"times") then some (w!"times", l.map fun (t : PTok) => if t.tok == .cmd w!"times" then { t with tok := .msym 44 } else t) else
    -- (`x\ast y`; not `x_\ast`)
    if l.any (·.tok == .cmd w!"ast") && !l.any (·.tok == .msym 95) then some (w!"ast", l.map fun (t : PTok) => if t.tok == .cmd w!"ast" then { t with tok := .msym 44 } else t) else
    let j := l.length - 1 - l.reverse.findIdx (·.tok == .msym 95)
    match within .lbrace .rbrace (l.drop (j + 1)) with
    | [t] => (index.lookup t.tok).map (·, within (.msym 40) (.msym 41) (l.take j))
    | _ => none

/-- `x_+=\max\{x,0\}`, `x_-=-\min\{x,0\}`: the positive or the negative part, which has a meaning for numbers and for real functions, `$f_+$`, and for nothing else. -/
def partMark (l r : List PTok) : Bool :=
  let bare := (r.map (·.tok)).filter fun t => ![Tok.lbrace, .rbrace, .cmd w!"left", .cmd w!"right"].contains t
  let bare := if bare.head? == some (.msym 45) then bare.drop 1 else bare
  (markName l).any (fun (n, _) => n == w!"subplus" || n == w!"subminus") && (match bare with
    | m :: o :: rest => (m == .cmd w!"max" || m == .cmd w!"min") && ((o == .csym 123 && rest.getLast? == some (.csym 125)) || (o == .msym 40 && rest.getLast? == some (.msym 41))) &&
        rest.contains (.mnum 0) && !rest.dropLast.any fun t => t == .csym 125 || t == .msym 41
    | _ => false)

/-- What stands behind `for`, if it gives letters their values: the letters, the formula, whether words tell the kind, whether the letters are all real numbers and nothing else
is said, and the rest of the sentence. -/
def rangeAhead (q : Items) : Option (List Codes × List PTok × Bool × Bool × Items) := do
  let words := q.takeWhile (!·.isM)
  let .mt ts :: more := q.drop words.length | none
  if !words.all (·.isIn rangeKinds) then none
  let reals (d : List PTok) : Bool := (d.map (·.tok)).filter (fun t => t != .lbrace && t != .rbrace) == [.cmd w!"mathbb", .mvar 82]
  let plain : List Codes := [w!"all", w!"every", w!"each", w!"any", w!"a", w!"an", w!"arbitrary"]
  let real : List Codes := [w!"real", w!"number", w!"numbers"]
  match rangedLetters ts with
  | some (vs, d) => some (vs, ts, false, reals d && words.all (·.isIn (plain ++ real)), more)
  | none =>
    let vs ← singles ts
    -- (`for real numbers $a$ and $b$`)
    let (vs, more) := match more with
      | c :: .mt us :: more' => match singles us with
        | some ws => if c.isIn [w!"and"] && !words.isEmpty then (vs ++ ws, more') else (vs, more)
        | none => (vs, more)
      | _ => (vs, more)
    let behind := more.head?.any (·.isIn [w!"real", w!"complex", w!"rational", w!"in", w!"positive", w!"negative", w!"nonnegative", w!"integer", w!"natural", w!"nonzero", w!"odd", w!"even"])
    if words.isEmpty && !behind then none else
    some (vs, ts, true, has [w!"real"] words && words.all (·.isIn (plain ++ real)), more)

/-- The two sides of `\|f\|=\sup_{x\in D}|f(x)|` and `\|f\|_\infty=\max_{x\in D}|f(x)|`, the function, and the tokens of the set `D`, where the formula names it. -/
def supremumNorm (b : List PTok) : Option (List PTok × List PTok × Tok × List Tok) := do
  let (l, r) ← definingSides b
  let bare (ts : List PTok) : List PTok := ts.filter fun t => match t.tok with
    | .cmd n => ![w!"left", w!"right", w!"bigl", w!"bigr", w!"big", w!"Bigl", w!"Bigr", w!"Big", w!"limits", w!"displaystyle"].contains n
    | .csym c => c != 44 && c != 33
    | _ => true
  let bars (t : Tok) : Bool := t == .csym 124 || [w!"lVert", w!"rVert", w!"Vert"].any (t == .cmd ·)
  let bar (t : Tok) : Bool := t == .msym 124 || [w!"lvert", w!"rvert", w!"vert"].any (t == .cmd ·)
  let toksOf (ts : List PTok) : List Tok := (ts.map fun (t : PTok) => t.tok).filter fun t => t != .lbrace && t != .rbrace
  let f ← match toksOf (bare l) with
    | [o, f, c] => if bars o && bars c then some f else none
    | [o, f, c, .msym 95, .cmd i] => if bars o && bars c && i == w!"infty" then some f else none
    | _ => none
  let o :: u :: rest := bare r | none
  if !(o.tok == .cmd w!"sup" || o.tok == .cmd w!"max") || u.tok != .msym 95 then none
  let (g, body) ← takeGroup rest
  let g := toksOf g
  match toksOf body with
  | [a, f', .msym 40, v, .msym 41, c] =>
    if !(bar a && bar c) || f' != f || g.head? != some v || v == f then none
    some (l, r, f, (g.dropWhile (· != .cmd w!"in")).drop 1)
  | _ => none

/-- `[n]=\{1,\dots,n\}` and `[n]=\{1,2,\dots,n\}`: the sign for the first `n` positive integers. -/
def segmentSign (l r : List PTok) : Bool :=
  let bare (ts : List PTok) : List Tok := (ts.map fun (t : PTok) => t.tok).filter fun t =>
    ![Tok.lbrace, .rbrace, .cmd w!"left", .cmd w!"right", .csym 44, .csym 33].contains t
  let dots (t : Tok) : Bool := [w!"dots", w!"ldots", w!"cdots", w!"dotsc"].any (t == .cmd ·)
  match bare l, bare r with
  | [.msym 91, n, .msym 93], .csym 123 :: .mnum 1 :: .msym 44 :: r' =>
    let r' := if r'.take 2 == [.mnum 2, .msym 44] then r'.drop 2 else r'
    (match r' with | [d, .msym 44, m, .csym 125] => dots d && m == n | _ => false) && (letterAt ((l.drop 1).filter fun t => t.tok != .cmd w!"left")).isSome
  | _, _ => false

/-- A sentence that names what its equation defines, where the equation gives the supremum norm of a function, or a sign the meaning that it has (`usual`): `We write
$\|f\|=\sup_{x\in[0,1]}|f(x)|$ for the supremum norm of $f$.`, `Let $|x|=\max\{x,-x\}$ denote the absolute value of $x$.`, `For $f\in C([0,1])$, let $\|f\|_\infty=…$ be its supremum
norm.` The words only say what this is called, and of which objects: `We write $l$ for $r$.` Without such words, `For $f\in C([0,1])$, let $\|f\|=…$.` is a definition as it stands.
`Let $[n]=\{1,\dots,n\}$.`, with or without them, says the same as `We write $[n]$ for $\{1,\dots,n\}$.` -/
def namedSign (usual : List PTok → List PTok → List PTok → Bool) (is : Items) : Option Items := do
  let frame : List Codes := [w!"we", w!"us", w!"let", w!"write", w!"set", w!"put", w!"define", w!"denote", w!"denotes", w!"by", w!"for", w!"the", w!"of", w!"here", w!"as", w!"usual",
    w!"below", w!"throughout", w!"always", w!"also", w!"is", w!"be", w!"its", w!"a", w!"an", w!"any", w!"every", w!"each", w!"all", w!"arbitrary", w!"on", w!"to", w!"from", [44],
    w!"norm", w!"supremum", w!"sup", w!"uniform", w!"maximum", w!"max", w!"infinity", w!"real", w!"valued", [45], w!"continuous", w!"bounded", w!"function", w!"functions"]
  let signs : List Codes := frame ++ [w!"and", w!"absolute", w!"value", w!"modulus", w!"euclidean", w!"standard", w!"ordinary", w!"length", w!"inner", w!"scalar", w!"dot", w!"product", w!"number",
    w!"numbers", w!"vector", w!"vectors", w!"two", w!"closed", w!"open", w!"interval", w!"between", w!"with", w!"endpoints"]
  let k ← (List.range is.length).find? fun (k : Nat) => match is[k]? with
    | some (.mt ts) => (definingSides (bodyOf ts)).any fun (l, r) => (supremumNorm (bodyOf ts)).isSome || usual l r [] || segmentSign l r
    | _ => false
  let ts ← (is[k]?).bind fun (i : Item) => match i with | .mt ts => some ts | _ => none
  let (l, r) ← definingSides (bodyOf ts)
  let rest := is.take k ++ is.drop (k + 1)
  let others : List (List PTok) := rest.filterMap fun i => match i with | .mt ts => some (bodyOf ts) | _ => none
  -- (`let $f$ be continuous`: an assumption; `let $l=r$ be the norm of $f$`: a name)
  let named : Bool := (List.range is.length).all fun j => !(is[j]?).any (·.isIn [w!"be", w!"is"]) || ((is[j + 1]?).any (·.isIn [w!"the", w!"its"]) && j == k + 1)
  if !named || (rest.filter (·.isIn [w!"let", w!"we", w!"us"])).length > 1 && !starts ph!"let us" is then none
  let nouns : List Codes := [w!"norm", w!"value", w!"modulus", w!"length", w!"product", w!"interval"]
  let says : Bool := has nouns rest
  let out := say (posOf is) ph!"we write" ++ [fm (posOf is) l] ++ say (posOf is) ph!"for" ++ [fm (posOf is) r]
  match supremumNorm (bodyOf ts) with
  | some (_, _, f, d) =>
    if !rest.all (fun i => i.isM || i.isIn frame) then none
    -- (the domain that the words name is the one of the formula)
    let bare (ts : List PTok) : List Tok := (ts.map fun (t : PTok) => t.tok).filter fun t => t != .lbrace && t != .rbrace
    let fits (o : List PTok) : Bool := match bare o with
      | [x] => x == f
      | x :: s :: more =>
        if x != f then bare o == d
        else if s == .cmd w!"colon" || s == .msym 58 then more.take d.length == d && !d.isEmpty && (more.drop d.length).drop 1 == [.cmd w!"mathbb", .mvar 82]
        else s == .cmd w!"in" && (more == [.mvar 67, .msym 40] ++ d ++ [.msym 41] || more == [.mvar 67] ++ d)
      | [] => false
    if !others.all fits then none
    -- (`For $f\in C([0,1])$, let $\|f\|=…$.` is read as it stands)
    let index : Bool := (bare l).any (· == .msym 95)
    let front : Bool := is.head?.any (·.isIn [w!"for"]) && k + 1 == is.length
    if !says && (others.isEmpty || (front && !index)) then none else some out
  | none =>
    let shown := letters (formulaOf 0 l)
    if segmentSign l r then
      let words : List Codes := frame ++ [w!"set", w!"first", w!"positive", w!"natural", w!"integer", w!"integers", w!"number", w!"numbers", w!"put", w!"when", w!"and", w!"up"]
      let defined : Bool := has [w!"let", w!"set", w!"put", w!"define", w!"write", w!"denote", w!"denotes", w!"denoted"] rest
      let ranges : Bool := others.all fun o => (listedIn o).any (fun ks => ks.all shown.contains) ||
        (rangedLetters (formulaOf 0 o)).any fun (vs, d) => vs.all shown.contains && (letters (formulaOf 0 d)).isEmpty
      if defined && ranges && rest.all fun i => i.isM || i.isIn words then some out else none
    else
    if !says || !rest.all (fun i => i.isM || i.isIn signs) then none
    if others.all fun o => (listedIn o).any (fun ks => ks.all shown.contains) || (rangedLetters (formulaOf 0 o)).any fun (vs, d) =>
        vs.all shown.contains && (usual l r o || (letters (formulaOf 0 d)).all shown.contains) then some out else none

/-- `We write $f(x)=x^2$ for $x\in\mathbb{R}$.` as `We set $f(x)=x^2$ for $x\in\mathbb{R}$.`, and a mark or an operation that is defined for the objects of a range, with whatever verb,
`Let $\bar x=1-x$ for $x\in\mathbb{R}$.`, `For $x\in\mathbb{R}$, let $x_+=\max\{x,0\}$.`, as `We set $\bar x\coloneqq1-x$ for $x\in\mathbb{R}$.` (`markApart`). Words behind such an
equation tell what it is called, `We write $B=\{x:|x|<1\}$ for the open unit ball.`: `Let $B=\{x:|x|<1\}$ denote the open unit ball.` `usual` says whether an equation gives a sign the
meaning that it has, `|x|=\max\{x,-x\}`: it is written `We write $|x|$ for $\max\{x,-x\}$.` then, which changes nothing. -/
def writtenDefinition (usual : List PTok → List PTok → List PTok → Bool) (toks : List PTok) : List PTok :=
  let verbs : List Codes := [w!"write", w!"set", w!"let", w!"put", w!"define"]
  if !toks.any (fun t => match t.tok with | .word w => !t.math && (verbs ++ [w!"denote", w!"denotes", w!"is", w!"use"]).contains (Grammar.lower w) | _ => false) then toks else
  let body := sentenceBody toks
  let is := items body
  let tail := toks.drop body.length
  let p := posOf is
  -- (`Let us set $b=a^2$.`)
  let us : Bool := (is.head?.any (·.isIn [w!"let"])) && (is[1]?).any (·.isIn [w!"us"]) && ((is[2]?).any (·.isIn [w!"define"]) || ((is[2]?).any (·.isIn [w!"set", w!"put"]) && (is[3]?).any (·.isM)))
  let is := if us then say p ph!"we" ++ is.drop 2 else is
  let toks := if us then flat is ++ tail else toks
  -- (`We use the notation $x^+=\max\{x,0\}$.`)
  let is := match is.findIdx? (·.isIn [w!"use"]) with
    | some k => match is.drop (k + 1) with
      | a :: b :: .mt ts :: r =>
        if a.isIn [w!"the"] && b.isIn [w!"notation", w!"notations"] && (definingSides (bodyOf ts)).isSome then is.take k ++ say p ph!"write" ++ .mt ts :: r else is
      | _ => is
    | none => is
  if let some out := namedSign usual is then flat out ++ tail else
  -- (`Let $c$ denote the constant $\frac1{\sqrt2}$.`: the number)
  let constant := (List.range is.length).find? fun (k : Nat) => k > 1 && k + 2 == is.length && (is[k]?).any (·.isIn [w!"constant"]) && (is[k - 1]?).any (·.isIn [w!"the"]) &&
    (is[k - 2]?).any (·.isIn [w!"be", w!"denote", w!"denotes", w!"for"]) && match is[k + 1]? with | some (.mt ts) => (single ts).isNone && !isStatement ts | _ => false
  if let some k := constant then flat (is.zipIdx.map fun (i, j) => match i with | .wd _ t => if j == k then .wd w!"number" (W t.pos w!"number") else i | _ => i) ++ tail else
  -- (`we can write $x=a+b$ for $a\in A$`: something else is said there)
  let opens (before : Items) : Bool := before.getLast?.all (·.isIn [[44], [59], w!"we", w!"us", w!"and", w!"then", w!"also", w!"now", w!"shall", w!"will", w!"simply", w!"always",
    w!"usually", w!"here", w!"again", w!"often", w!"sometimes", w!"therefore", w!"thus", w!"hence", w!"just"])
  let capital (t : PTok) : Bool := match t.tok with | .word (c :: _) => 65 ≤ c && c ≤ 90 | _ => false
  let front (before : Items) : Items := match before.reverse with
    | u :: v :: more => if u.isIn [w!"us"] && v.isIn [w!"let"] then more.reverse else if u.isIn [w!"we"] then (v :: more).reverse else before
    | [u] => if u.isIn [w!"we"] then [] else before
    | [] => []
  -- (`We write`, `Set`, `Let`: the sentence `We write $l$ for $r$`)
  let notation' (before : Items) (ds : List (List PTok × List PTok)) : Items :=
    front before ++ say p ph!"we write" ++ ((ds.map fun (l, r) => [fm p l] ++ say p ph!"for" ++ [fm p r]).intersperse (say p ph!"and")).flatten
  -- (`l` is a mark or a sign for letters that `r` names, and nobody has given them values: `$x^+=\max\{x,0\}$ for the positive part of $x$`)
  let ownMark (l r : List PTok) : Bool :=
    -- (`x` itself, and not only the terms `x_n`)
    let alone (v : Codes) : Bool := (r.zip (r.drop 1 ++ [period p])).any fun (t, u) => symKey t == v && u.tok != .msym 95
    complementMark l r || markedSide ((letters (formulaOf 0 l)).filter alone) l != 0 && !usual l [] []
  -- (`Let us write` becomes `We set`)
  let replaced (at' : List (Nat × Codes)) : Items :=
    let out : Items := is.zipIdx.map fun (i, k) => match i, at'.lookup k with
      | .wd _ t, some w => .wd w (W t.pos (if capital t then w.zipIdx.map fun (c, j) => if j == 0 then c - 32 else c else w))
      | i, _ => i
    if starts ph!"let us" is && !at'.isEmpty then say p ph!"we" ++ out.drop 2 else out
  -- (`1`: every left side is a mark like `x^+` or `\bar x`, which stands for a function of its own; `2`: operations whose signs have no other meaning; `3`: marks that their right sides
  -- explain for one kind of objects only. Another sign, `x*y`, keeps its usual meaning)
  let marked (vs : List Codes) (ds : List (List PTok × List PTok)) (reals : Bool) : Option Nat :=
    let kinds := ds.map fun (l, r) => if complementMark l r || fractionMark l r || (reals && partMark l r) then 3 else if usual l [] [] then 0 else match markedSide vs l with
      | 2 => if l.any (isOwnOperation ·.tok) && !l.any (·.tok == .msym 95) then 2 else if (markName l).isSome then 1 else 0
      | k => k
    match kinds with
    | k :: more => if k != 0 && more.all (· == k) then some k else none
    | [] => none
  -- (the range in a formula: `for every real number $x$` as `for $x\in\mathbb{R}$`)
  let bareRange (q : Items) : Option (List PTok) := do
    let said := q.takeWhile (!·.isM)
    let (vs, ts, words, reals, more) ← rangeAhead q
    let at' (t : Tok) : PTok := ⟨t, posOf q, true⟩
    if !more.isEmpty then none
    else if !words then if said.all (·.isIn [w!"all", w!"every", w!"each", w!"any", w!"a", w!"an", w!"arbitrary", w!"real", w!"number", w!"numbers"]) then some (bodyOf ts) else none
    else if !reals then none else
    let names ← vs.mapM fun v => if v.length == 1 || Math.greekNames.contains (v.drop 1) || v.contains 95 then Grammar.nameTok v else none
    some (((names.map fun t => [at' t]).intersperse [at' (.msym 44)]).flatten ++ [at' (.cmd w!"in"), at' (.cmd w!"mathbb"), at' .lbrace, at' (.mvar 82), at' .rbrace])
  -- (what the words behind an equation say of its letters: the range of `the positive part of a real number $x$`, `some none` for `the positive part of $x$`)
  let toldOf (l : List PTok) (rest : Items) : Option (Option (List PTok)) :=
    let shown := letters (formulaOf 0 l)
    let ks := (List.range rest.length).filter fun k => (rest[k]?).any (·.isM)
    let ranges := ks.filterMap fun k =>
      let q := ((rest.take k).reverse.takeWhile (·.isIn rangeKinds)).reverse ++ rest.drop k
      (rangeAhead q).map fun (vs, _, _, _, _) => if vs.all shown.contains then bareRange q else none
    if ranges.isEmpty then
      if rest.all fun i => match i with | .mt ts => (listedIn (bodyOf ts)).any (·.all shown.contains) | _ => true then some none else none
    else match ks, ranges with
      | [_], [some range] => some (some range)
      | _, _ => none
  -- (`We set $x^+\coloneqq\max\{x,0\}$ for $x\in\mathbb{R}$.`)
  let defined (before : Items) (ds : List (List PTok × List PTok)) (range : List PTok) : Items :=
    front before ++ say p ph!"we set" ++ ((ds.map fun (l, r) => [fm p (l ++ ⟨.cmd w!"coloneqq", p, true⟩ :: r)]).intersperse (say p ph!"and")).flatten ++ say p ph!"for" ++ [fm p range]
  -- (`For $x\in\mathbb{R}$, let $x^+=\max\{x,0\}$.`: a definition whose range `q` stands in front)
  let forRange (ds : List (List PTok × List PTok)) (q : Items) : Option (List PTok) := do
    let (vs, ts, words, reals, more) ← rangeAhead q
    if !more.isEmpty || !ds.all (fun (l, r) => definesFor vs ts words l r) then none
    if ds.all (fun (l, r) => usual l r (bodyOf ts)) then some (flat (notation' [] ds)) else
    match marked vs ds reals, bareRange q with
    | some 3, _ => if reals then some (flat (notation' [] ds)) else none
    | some _, some range => some (flat (defined [] ds range))
    | _, _ => none
  -- (the range in front of a verb, `none` if there is none)
  let ahead (before : Items) : Option Items := if !before.head?.any (·.isIn [w!"for"]) then none else
    let r := (before.drop 1).reverse.dropWhile fun x => x.isIn [w!"we", w!"us", w!"let", w!"denote", w!"by"]
    some (r.dropWhile (·.isIn [[44]])).reverse
  -- (`We write $x^+=\max\{x,0\}$ for the positive part of $x$`: a notation, and a function where the words say for which `x`)
  let called (before : Items) (l r : List PTok) (told : Option (Option (List PTok))) : Option (List PTok) :=
    if usual l r [] then some (flat (notation' before [(l, r)])) else if !ownMark l r then none else
    match told with
    | some none => some (flat (notation' before [(l, r)]))
    | some (some range) => if complementMark l r || fractionMark l r || (partMark l r && (range.reverse.take 2).any (·.tok == .mvar 82)) then some (flat (notation' before [(l, r)])) else some (flat (defined before [(l, r)] range))
    | none => none
  let one (i : Nat) : Option (List PTok) := do
    let v ← is[i]?
    if !v.isIn verbs || !opens (is.take i) then none
    let rest := is.drop (i + 1)
    let run := rest.takeWhile fun x => x.isM || x.isIn [[44], w!"and"]
    if !run.head?.any (·.isM) then none
    let ds ← (run.filterMap fun x => match x with | .mt ts => some (bodyOf ts) | _ => none).mapM definingSides
    let writes := v.isIn [w!"write"]
    match rest.drop run.length with
    | con :: q =>
      if !con.isIn [w!"for", w!"if", w!"when", w!"whenever"] then none
      match rangeAhead q with
      | some (vs, ts, words, reals, more) =>
        if (words && !con.isIn [w!"for"]) || !ds.all (fun (l, r) => definesFor vs ts words l r) then none
        let set : List (Nat × Codes) := (if writes then [(i, w!"set")] else []) ++
          if con.isIn [w!"when", w!"whenever"] then [(i + 1 + run.length, w!"for")] else []
        if more.isEmpty && ds.all (fun (l, r) => usual l r (bodyOf ts)) then some (flat (notation' (is.take i) ds)) else
        let changed : Option (List PTok) := if set.isEmpty then none else some (flat (replaced set))
        match more.isEmpty, marked vs ds reals, bareRange q with
        | true, some 3, _ => if reals then some (flat (notation' (is.take i) ds)) else changed
        | true, some k, some range => if k == 2 && set.isEmpty && q.length == 1 then none else some (flat (defined (is.take i) ds range))
        | _, _, _ => changed
      | none =>
        -- (`for the open unit ball`: a name; not `for the relation …`)
        match ds, q with
        | [(l, r)], art :: name =>
          -- (`the $n$th harmonic number`)
          -- (a set of numbers, `\mathbb{N}_0=\{0,1,2,\dots\}`: `Marks.namedNumbers`)
          if !writes || !con.isIn [w!"for"] || !art.isIn [w!"the"] || !name.any (!·.isM) || (single (formulaOf 0 r)).isSome || l.head?.any (·.tok == .cmd w!"mathbb") then none
          -- (`For $x\in\mathbb{R}$, we write $x^+=\max\{x,0\}$ for the positive part of $x$.`)
          let told := toldOf l name
          if let some out := if told.isSome then (ahead (is.take i)).bind (forRange ds) else none then some out else
          if let some out := if (ahead (is.take i)).isSome then none else called (is.take i) l r told then some out else
          if has [w!"relation", w!"statement", w!"condition", w!"fact", w!"event", w!"equation", w!"property", w!"equality", w!"assertion", w!"claim", w!"proposition", w!"case", w!"existence",
            w!"identity"] name then none
          -- (`For a copula $C$, we write $C^\top(u,v)\coloneqq C(v,u)$ for the transpose of $C$.`: a function for each object of the range in front)
          if (ahead (is.take i)).isSome && (l[1]?).any (·.tok == .msym 94) && l.getLast?.any (·.tok == .msym 41) then none
          some (flat (front (is.take i) ++ say p ph!"let" ++ run.filter (·.isM) ++ say p ph!"denote" ++ q))
        | _, _ => none
    | [] =>
      -- (`We write $x^+=\max\{x,0\}$.`)
      if writes && run.getLast?.any (·.isM) && ds.all (fun (l, r) => ownMark l r) && !is.head?.any (·.isIn [w!"for"]) then some (flat (notation' (is.take i) ds)) else
      -- (`For $x\in\mathbb{R}$, let $x_+=\max\{x,0\}$.`: the range in front)
      if !is.head?.any (·.isIn [w!"for"]) || !run.getLast?.any (·.isM) then none
      forRange ds (← ahead (is.take i))
  -- (`Let $x^+=\max\{x,0\}$ denote the positive part of $x$.`, `We denote by $x^+=\max\{x,0\}$ the positive part of $x$.`)
  let calledSo : Option (List PTok) := do
    let k ← is.findIdx? fun (i : Item) => match i with | .mt ts => (definingSides (bodyOf ts)).isSome | _ => false
    let .mt ts :: v :: rest := is.drop k | none
    let (l, r) ← definingSides (bodyOf ts)
    let before := is.take k
    -- (what stands in front beside the range: `let`, `we denote by`)
    let range := ahead before
    let verb := if range.isNone then before else (before.reverse.takeWhile fun x => !x.isM && x.key != [44]).reverse
    let named : Bool := if before.getLast?.any (·.isIn [w!"by"]) then v.isIn [w!"the", w!"its"] && has [w!"denote"] before else
      rest.head?.any (·.isIn [w!"the", w!"its"]) && ((v.isIn [w!"denote", w!"be"] && verb.length == 1 && verb.all (·.isIn [w!"let"])) ||
        (v.isIn [w!"denotes", w!"is"] && range.isNone && before.all (·.isIn [w!"here", w!"as", w!"usual", [44]])))
    let told := toldOf l rest
    if !named || told.isNone then none
    match range with
    | some q => forRange [(l, r)] q
    | none => if usual l r [] && !ownMark l r then none else called [] l r told
  match ((List.range is.length).findSome? one).orElse fun _ => calledSo with
  | some out => out ++ tail
  | none => toks

/-- `We set $\bar x\coloneqq1-x$ for $x\in\mathbb{R}$.` (`writtenDefinition`) as `We set $\operatorname{bar}(x)\coloneqq1-x$ for $x\in\mathbb{R}$.` and `We write $\bar x$ for
$\operatorname{bar}(x)$.`: the mark has a meaning for the objects of the range, and for no others. All other sentences are one sentence. -/
def markApart (toks : List PTok) : List (List PTok) :=
  let body := sentenceBody toks
  match (items body).reverse with
  | .mt range :: f :: rest =>
    let ds := (rest.takeWhile fun x => x.isM || x.isIn [w!"and"]).reverse
    let front := (rest.drop ds.length).reverse
    let vs : List Codes := ((rangedLetters range).map (·.1)).getD []
    let word (p : Nat) (n : Codes) (args : List PTok) : List PTok :=
      let at' (t : Tok) : PTok := ⟨t, p, true⟩
      [at' (.cmd w!"operatorname"), at' .lbrace] ++ n.map (fun c => at' (.mvar c)) ++ [at' .rbrace, at' (.msym 40)] ++ args ++ [at' (.msym 41)]
    let each : List (Item × Option (List PTok × List PTok)) := ds.map fun x => match x with
      | .mt ts => match definingSides (bodyOf ts) with
        | some (l, r) => match if markedSide vs l == 2 then markName l else none with
          | some (n, args) =>
            let p := (l.head?.map (·.pos)).getD 0
            (fm p (word p n args ++ ⟨.cmd w!"coloneqq", p, true⟩ :: r), some (l, word p n args))
          | none => (x, none)
        | none => (x, none)
      | _ => (x, none)
    let signs := each.filterMap (·.2)
    if signs.isEmpty || !f.isIn [w!"for"] || !(front.drop (front.length - 2)).map (·.key) == ph!"we set" then [toks] else
    (flat (front ++ each.map (·.1) ++ [f, .mt range]) ++ toks.drop body.length) :: signs.map fun (l, w) =>
      let p := (l.head?.map (·.pos)).getD 0
      flat (say p ph!"We write" ++ [fm p l] ++ say p ph!"for" ++ [fm p w]) ++ [period p]
  | _ => [toks]

/-- `We denote by $\mathbb{Z}$ the set of integers and by $\mathbb{Q}$ the set of rational numbers.`, `We denote the integers by $\mathbb{Z}$ and the rational numbers by
$\mathbb{Q}$.`, `The set of integers is denoted by $\mathbb{Z}$ and the set of rational numbers by $\mathbb{Q}$.`, `Let $\mathbb{Z}$ denote the set of integers and $\mathbb{Q}$ the
set of rational numbers.`, `We write $x^+$ for $\max\{x,0\}$ and $x^-$ for $\max\{-x,0\}$.`: a sentence for each name, with the verb that the words after the first name leave
out. All others are one sentence. -/
def namesApart (toks : List PTok) : List (List PTok) :=
  let said : List Codes := [w!"by", w!"denote", w!"denotes", w!"denoted", w!"write"]
  if !toks.any (fun t => match t.tok with | .word w => !t.math && (said.drop 1).contains (Grammar.lower w) | _ => false) then [toks] else
  let body := sentenceBody toks
  let is := items body
  let joins (i : Item) : Bool := i.isIn [[44], w!"and"]
  let article (i : Item) : Bool := i.isIn [w!"the", w!"a", w!"an"]
  -- (the parts of a list `A, B and C`, where `starts` says how each of them begins)
  let cut (starts : Items → Bool) (r : Items) : List Items :=
    let ks := (List.range r.length).filter fun (k : Nat) => k > 0 && starts (r.drop k) && (r[k - 1]?).any joins
    ((0 :: ks).zip (ks ++ [r.length])).map fun (a, b) =>
      let part := (r.take b).drop a
      if b == r.length then part else (part.reverse.dropWhile joins).reverse
  -- (`$A$ the set of …` and `the set of … by $A$`, with one name each)
  let named (p : Items) : Bool := match p with
    | .mt _ :: x :: _ :: _ => article x && !has said p
    | _ => false
  let byName (p : Items) : Bool := match p.reverse with
    | .mt _ :: v :: rest => v.isIn [w!"by"] && rest.length > 1 && rest.getLast?.any article && !has said rest
    | _ => false
  let moved (p : Nat) (r : Items) : Items := r.map fun i => match i with
    | .wd w t => .wd w { t with pos := p }
    | .ot t => .ot { t with pos := p }
    | .mt ts => .mt (ts.map fun (t : PTok) => { t with pos := p })
  let sentences (parts : List Items) (whole : (Items → Items) → Items → Items) : List (List PTok) := parts.zipIdx.map fun (part, j) =>
    let p := posOf part
    let ts := match flat (whole (if j == 0 then id else moved p) part) with
      | t :: r => (match t.tok with | .word (c :: cs) => { t with tok := .word ((if 97 ≤ c && c ≤ 122 then c - 32 else c) :: cs) } | _ => t) :: r
      | [] => []
    if j + 1 == parts.length then ts ++ toks.drop body.length else ts ++ [period p]
  -- (`$x^+$ for $\max\{x,0\}$`, `$\mathbb{Z}$ for the set of integers`)
  let written (p : Items) : Bool := match p with
    | .mt _ :: f :: x => f.isIn [w!"for"] && !has (w!"for" :: said) x && (match x with | [.mt _] => true | y :: _ :: _ => article y | _ => false)
    | _ => false
  let k := is.findIdx (·.isIn (said.drop 1))
  let lead := is.take (k + 1)
  let r := is.drop (k + 1)
  let denote : Bool := (is[k]?).any (·.isIn [w!"denote"])
  let agent : Bool := (is.take k).getLast?.any (·.isIn [w!"we", w!"us"])
  let found : List (List PTok) :=
    if (is[k]?).any (·.isIn [w!"write"]) then
      let parts := cut (fun x => match x with | .mt _ :: f :: _ => f.isIn [w!"for"] | _ => false) r
      -- (not `the sum of $g$ and $h$ for $x\in A$`)
      -- (`We write $B(a,b,x,r,t)$ for the price with values $a$ and $b$ for the probability $x$, the rate $r$ and …`: `$b$ for the probability` is no name of its own)
      let ownName (p q : Items) : Bool := match p.head?, q.head? with
        | some (.mt a), some (.mt b) => (match single b with | some v => (single a).isNone && (letters a).contains v | none => false)
        | _, _ => false
      let clear : Bool := ((parts.zip (parts.drop 1)).all fun (p, q) => q.length != 3 || p.length == 3 || !p.getLast?.any (·.isM)) &&
        (List.range parts.length).all fun j => (parts.take j).all fun p => !ownName p (parts.getD j [])
      if agent && clear && parts.all written then sentences parts fun at' p => at' lead ++ p else []
    else if denote && agent && r.head?.any (·.isIn [w!"by"]) then
      let parts := cut (fun x => match x with | b :: .mt _ :: _ => b.isIn [w!"by"] | _ => false) r
      if parts.all fun p => named (p.drop 1) then sentences parts fun at' p => at' lead ++ p else []
    else if denote && agent then
      let parts := cut (fun x => x.head?.any article) r
      if parts.all byName then sentences parts fun at' p => at' lead ++ p else []
    else if denote then
      match is with
      | l :: .mt a :: _ =>
        if !l.isIn [w!"let"] || k != 2 then [] else
        let parts := cut (fun x => match x with | .mt _ :: y :: _ => article y | _ => false) (.mt a :: r)
        if parts.all named then sentences parts fun at' p => at' [l] ++ p.take 1 ++ at' ((is.drop k).take 1) ++ p.drop 1 else []
      | _ => []
    else
      -- (`is denoted by`)
      let verb := (is.drop (k - 1)).take 2
      let parts := cut (fun x => x.head?.any article) is
      match parts with
      | first :: more =>
        if first.length == k + 3 && (is[k - 1]?).any (·.isIn [w!"is", w!"are"]) && (is[k + 1]?).any (·.isIn [w!"by"]) && (is[k + 2]?).any (·.isM) && !has said (is.take k) && more.all byName then
          sentences parts fun at' p => if p.length == k + 3 && has [w!"denoted"] p then p else p.take (p.length - 2) ++ at' verb ++ p.drop (p.length - 2)
        else []
      | [] => []
  if found.length < 2 then [toks] else found

/-! ### The search -/

/-- The letters of the objects that the last words of a phrase introduce, `X` of `subsets $A$ and $B$ of a set $X$`. -/
def complementLetters : Items → List Codes
  | [] => []
  | i :: r => (if i.isIn [w!"of", w!"in", w!"on", w!"over", w!"from", w!"between"] && r.head?.any (·.isIn [w!"a", w!"an"]) then
      let ws := (r.drop 1).takeWhile fun x => !x.isM && x.key != [44] && !x.isIn usingWords
      match r.drop (ws.length + 1) with
      | .mt ts :: _ => if ws.isEmpty then [] else headLetters ts
      | _ => []
    else []) ++ complementLetters r

/-- The letters that a sentence introduces for those behind it: the `x` of `Let $x\in A$.`, of `For every $x\in A$ we have …` and of `Suppose that
$x>0$.`; all of `Let $A$ and $B$ be subsets of a set $X$.` -/
def givenBy (p : List PTok) : List Codes :=
  let is := items (sentenceBody p)
  let named (q : Items) : List Codes :=
    -- (`$x\in A$ and $y\in B$`, `$a<b$`)
    let objs := (q.dropWhile (!·.isM)).takeWhile fun i => i.isM || i.isIn [[44], w!"and"]
    ((phraseNames q).map (·.1) ++ (objs.flatMap fun i => match i with | .mt ts => introduces { avoid := [] } ts | _ => []) ++ complementLetters q).eraseDups
  match is with
  | .wd w _ :: r =>
    if [w!"let", w!"fix", w!"take", w!"choose", w!"pick", w!"given"].contains w then
      named (is.takeWhile fun i => !i.isIn [w!"for", w!"with", w!"such", w!"satisfying", w!"where", w!"if"])
    else if [w!"suppose", w!"assume"].contains w then
      let own := phraseLetters r
      (lettersIn (r.takeWhile fun i => !i.isIn [w!"for"])).filter (!own.contains ·)
    else named ((front 4 is).1.takeWhile fun i => !i.isIn [w!"if"])
  | _ => []

/-- Whether the sentences that a step makes of one sentence introduce a letter twice, with something said of the first one: `Let $x>0$.` and `For all real numbers $x$
and $y$ we have $A$.` for `If $x>0$, then $A$ for all real numbers $x$ and $y$.`, or `Let $x>0$.` and `$A$, where $x$ is a real number.` In the sentence there is one `x`, and
the second one would hide what is said of the first. -/
def hidesCondition (known : List Codes) (v : List (List PTok)) : Bool :=
  let introduction (p : List PTok) : Bool := (items (sentenceBody p)).head?.any
    (·.isIn [w!"let", w!"fix", w!"suppose", w!"assume", w!"take", w!"choose", w!"pick", w!"consider"])
  match v with
  | [] | [_] => false
  | _ => (v.foldl (fun (hidden, mine) p =>
      if hidden then (true, mine)
      else if introduction p then (false, mine ++ (givenBy p).filter (!known.contains ·))
      else ((((phraseNames (items (sentenceBody p))).map (·.1)) ++ Grammar.whereLetters p).any mine.contains, mine)) (false, [])).1

/-- What the search has seen: each sentence with its readings. -/
abbrev Seen (α : Type) := List (List Tok × List (List α))

/-- The readings of a sentence (`read`, which gets the letters of `Ctx.given` too), or of the sentences that the steps turn it into: a search in
the depth with at most `f` steps one after another. `every` asks also for the readings after the first
one, for a sentence whose first reading does not compile. Each sentence is read once, and at most
`limit` of them. -/
def search {α : Type} (read : List Codes → List PTok → List (List α)) (every : Bool) (limit : Nat) :
    Nat → Ctx → Seen α → List PTok → Seen α × List (List α)
  | 0, c, seen, ts => (seen, read c.given ts)
  | f + 1, c, seen, ts =>
    let own := read c.given ts
    if !own.isEmpty && !every then (seen, own) else
    (steps c ts).foldl (fun (seen, acc) v =>
      if (!acc.isEmpty && !every) || acc.length ≥ 16 || seen.length ≥ limit || hidesCondition (c.avoid ++ c.given) v || whereLate v then (seen, acc) else
      let part (s : Ctx × Seen α × Option (List (List (List α)))) (e : List PTok × Nat) : Ctx × Seen α × Option (List (List (List α))) :=
        let (p, i) := e
        match s with
        | (c, seen, none) => (c, seen, none)
        | (c0, seen, some rs) =>
          -- (the readings of a sentence with others behind it may be fewer: a key of its own)
          let c := { c0 with later := (v.drop (i + 1)).map (fun ts => outerLetters (items (sentenceBody ts))) ++ c0.later }
          -- (as may those of one that names a letter which the sentences in front of it introduce)
          let key := p.map (·.tok) ++ (if c.later.isEmpty then [] else [Tok.punct 0]) ++ ((letters p).filterMap fun n => if c.given.contains n then some (Tok.word n) else none) ++
            (letters p).filterMap fun n => if c.conds.contains n then some (Tok.cmd n) else none
          let nouns : List Codes := [w!"integer", w!"integers", w!"number", w!"numbers", w!"prime", w!"primes", w!"natural", w!"rational", w!"rationals", w!"irrational", w!"reals"]
          let kind : Bool := p.any fun t => match t.tok with | .word w => nouns.contains (Grammar.lower w) | .cmd k => k == w!"in" | _ => false
          let bare : List Codes := if kind then [] else (letters p).filter fun n => !(c.avoid.contains n || c.given.contains n)
          let (seen, r) := match seen.lookup key with
            | some r => (seen, r)
            | none =>
              let (seen, r) := search read every limit f c ((key, []) :: seen) p
              ((key, r) :: seen, r)
          ({ c0 with avoid := c.avoid ++ letters p, prev := p, given := c.given ++ givenBy p, conds := c.conds ++ bare }, seen, if r.isEmpty then none else some (rs ++ [r]))
      let (_, seen, rs) := v.zipIdx.foldl part (c, seen, some [])
      let whole : List (List α) := match rs with
        | none => []
        | some rs =>
          let n := (rs.map (·.length)).foldl max 1
          -- (some of each step, so that every step has its turn)
          (List.range (if every then min n 6 else 1)).map fun i => (rs.map fun r => ((r[i]?).orElse fun _ => r.getLast?).getD []).flatten
      (seen, acc ++ whole)) (seen, own)

/-- The readings of a sentence that has none of its own. -/
def readings {α : Type} (read : List Codes → List PTok → List (List α)) (every : Bool) (limit : Nat) (c : Ctx) (ts : List PTok) : List (List α) :=
  -- (its own readings were tried, without what a sentence in front of it says of its letters: `Let $n$ be an integer. Suppose that $n$ is even.`)
  let key := ts.map (·.tok)
  (search (fun given t => if t.map (·.tok) == key && !(letters t).any given.contains then [] else read given t) every limit 7 c [(key, [])] ts).2

/-! ### Before every reading

Words that say what a formula writes, in the place of which the formula stands. -/

/-- `$x$ in $S$` at the front as `$x\in S$`, with what follows; with `be`, `$x$ be in $S$`. -/
def memberFront (be : Bool) (is : Items) : Option (Item × Items) := do
  let (xs, r) ← letterFront (is.length + 1) is
  let r ← if be then after [ph!"be"] r else some r
  let .mt s :: r' ← after [ph!"in"] r | none
  let b := bodyOf s
  if b.isEmpty || isStatement s || (splitTop (· == .msym 44) b).isSome then none
  let p := posOf is
  some (fm p (xs ++ [⟨.cmd w!"in", p, true⟩] ++ b), r')

/-- The words after which `$x$ in $S$` says over what `x` ranges. Not `for` and `with` alone: `a cover for $T$ in $G$`, `the product of $a$ with $b$ in $A$`. -/
def memberWords : List Codes := [w!"all", w!"every", w!"each", w!"any", w!"some", w!"no", w!"one", w!"unique", w!"given", w!"fix", w!"take", w!"choose", w!"pick"]

/-- The sentence with `$x\in S$` for `$x$ in $S$` where the words say that `x` ranges over `S` (`for all $x$ in $S$`, `every $x$ in $S$`,
`there is an $x$ in $S$`, `let $x$ be in $S$`, `$f(x)>0$ for $x$ in $S$`), and without words before an interval that only repeat what the formula writes
(`on the closed interval $[0,1]$`). -/
def inFormulas (toks : List PTok) : List PTok :=
  let is := items toks
  if !has [w!"in", w!"interval"] is then toks else
  let rec intervals : Nat → Items → Items → Items
    | 0, acc, r => acc.reverse ++ r
    | _ + 1, acc, [] => acc.reverse
    | f + 1, acc, i :: r =>
      match (if acc.head?.any (·.isIn [w!"in", w!"on", w!"to", w!"of", w!"into", w!"onto", w!"over", w!"from"]) then intervalInWords (i :: r) else none) with
      | some (x, r') => intervals f (x :: acc) r'
      | none => intervals f (i :: acc) r
  let is := if has [w!"interval"] is then intervals (is.length + 1) [] is else is
  -- (`more`: behind such a phrase, `for all $x$ in $S$ and $y$ in $T$`)
  let rec members : Nat → Bool → Items → Items → Items
    | 0, _, acc, r => acc.reverse ++ r
    | _ + 1, _, acc, [] => acc.reverse
    | f + 1, more, acc, i :: r =>
      let article := i.isIn [w!"a", w!"an"] && acc.head?.any (·.isIn [w!"is", w!"exists"]) && (acc.drop 1).head?.any (·.isIn [w!"there"])
        || (i.isIn [w!"a", w!"an"] && acc.head?.any (·.isIn [w!"exists"]))
      let ranges : Bool := i.isIn memberWords || article || (more && i.isIn [w!"and"]) ||
        (i.isIn [w!"for"] && match acc.head? with
          | none => true
          | some (.mt ts) => isStatement ts && (match letterFront (r.length + 1) r with | some (xs, _) => (letters (formulaOf 0 xs)).all (letters ts).contains | none => false)
          | _ => false)
      let found := if ranges then memberFront false r else if i.isIn [w!"let"] then memberFront true r else none
      match found with
      | some (x, r') => members f true (x :: (if article then acc else i :: acc)) r'
      | none => members f false (i :: acc) r
  let out := if has [w!"in"] is then members (is.length + 1) false [] is else is
  let new := flat out
  if new.map (·.tok) == toks.map (·.tok) then toks else new

/-- The parts of a formula between commas outside brackets, without spaces. -/
def commaParts (b : List PTok) : List (List PTok) :=
  (withTop 0 (b.filter fun t => t.tok != .cmd w!"quad" && t.tok != .cmd w!"qquad")).foldr (fun (p : PTok × Bool) acc =>
    if p.2 && p.1.tok == .msym 44 then [] :: acc else match acc with
    | q :: r => (p.1 :: q) :: r
    | [] => [[p.1]]) [[]]

/-- A definition by a pair (`loosePairs`): the symbol that it defines, its subscript, its name with the subscript, and the finding. -/
structure LoosePair where
  key : Codes
  sub : List Tok
  name : Codes
  msg : Codes
  /-- The symbol of a function, `$f(x)=(\cos x,\sin x)$`: the pair is its value. -/
  args : Bool := false

/-- Whether a sentence may define a symbol by a pair, `$I\coloneqq(a,b)$`: a test of its tokens alone. -/
def writesPair : List PTok → Bool
  | t :: u :: rest => (u.tok == .msym 40 && (t.tok == .msym 61 || t.tok == .cmd w!"coloneqq")) || writesPair (u :: rest)
  | _ => false

/-- What stands behind the symbol, where the tokens start with it (`t :: r`). A symbol with a letter as its subscript is one of a family, `I_t` and `I_0`. -/
def LoosePair.behind (p : LoosePair) (t : PTok) (r : List PTok) : Option (List PTok) :=
  let family : Bool := !(letters (formulaOf 0 (p.sub.map fun t => ⟨t, 0, true⟩))).isEmpty
  let (sym, r) : List PTok × List PTok := match t.tok, r with
    | .cmd _, u :: _ => if u.tok != .lbrace then ([t], r) else (match takeGroup r with | some (g, r') => (t :: g, r') | none => ([t], r))
    | _, _ => ([t], r)
  if (sym.map symKey).flatten != p.key then none else
  match r with
  | u :: r' =>
    if u.tok != .msym 95 then (if p.sub.isEmpty then some r else none) else
    match takeGroup r' with
    | some (g, r'') => if !p.sub.isEmpty && (family || (unbrace g).map (·.tok) == p.sub) then some r'' else none
    | none => none
  | [] => if p.sub.isEmpty then some [] else none

/-- Whether the symbol is written in small letters, as the letters of points and vectors are. -/
def LoosePair.isSmall (p : LoosePair) : Bool := match p.key with
  | 92 :: w => Math.greekNames.contains w && w.head?.any fun c => 97 ≤ c && c ≤ 122
  | c :: _ => 97 ≤ c && c ≤ 122
  | [] => false

/-- Whether words say something of the symbol that is said of sets alone, and of no pair: `$I$ is open`, `$I$ is an interval`, `the supremum of $I$`, `every element of $I$`. The
entries of a pair are its elements too, and numbers in it: such words count only for a symbol in capital letters. A pair can contain a number, and has a maximum. -/
def LoosePair.isSetByWords (p : LoosePair) (is : Items) : Bool :=
  let alone (i : Item) : Bool := match i with
    | .mt ts => (match bodyOf ts with | t :: r => (p.behind t r).any (·.isEmpty) | [] => false)
    | _ => false
  -- (`Let $f(x)=(\cos x,\sin x)$. Then $f$ is bounded.`: said of the function)
  if p.args || !is.any alone then false else
  let large : Bool := !p.isSmall
  let light : List Codes := [w!"not", w!"also", w!"both", w!"either", w!"neither", w!"therefore", w!"thus", w!"hence", w!"always", w!"again", w!"clearly", w!"still", w!"a", w!"an", w!"the",
    w!"all", w!"pairwise", w!"mutually", w!"relatively", w!"countably", w!"uncountably", w!"nowhere", w!"borel", w!"lebesgue", w!"non", [45]]
  let kinds : List Codes := [w!"open", w!"closed", w!"clopen", w!"compact", w!"precompact", w!"unbounded", w!"connected", w!"disconnected", w!"convex", w!"empty", w!"nonempty", w!"infinite",
    w!"countable", w!"uncountable", w!"dense", w!"disjoint", w!"measurable", w!"set", w!"sets", w!"subset", w!"subsets", w!"interval", w!"intervals", w!"subinterval", w!"subintervals",
    w!"bounded"] ++ (if large then [w!"finite"] else [])
  let counts : List Codes := [w!"no", w!"many", w!"infinitely", w!"finitely", w!"uncountably", w!"countably", w!"exactly", w!"only", w!"at", w!"least", w!"most", w!"one", w!"two", w!"a", w!"an",
    w!"the", w!"lebesgue", w!"largest", w!"smallest", w!"greatest"]
  let parts : List Codes := [w!"supremum", w!"infimum", w!"measure"] ++ (if large then [w!"element", w!"elements"] else [])
  let isOf (w : Codes) (before : Items) : Bool :=
    [w!"supremum", w!"infimum", w!"closure", w!"interior", w!"boundary", w!"complement", w!"subset", w!"subsets", w!"subinterval", w!"subintervals", w!"diameter", w!"cardinality",
      w!"cover", w!"covering"].contains w ||
    (large && [w!"element", w!"elements", w!"point", w!"points", w!"union", w!"intersection"].contains w) ||
    ([w!"bound", w!"bounds"].contains w && before.head?.any (·.isIn [w!"upper", w!"lower"])) ||
    (w == w!"measure" && before.head?.any (·.isIn [w!"lebesgue", w!"the"])) || (w == w!"function" && before.head?.any (·.isIn [w!"indicator", w!"characteristic"]))
  let rec go : Items → Items → Bool
    | _, [] => false
    | before, i :: r =>
      let here : Bool := alone i && (
        let list := r.dropWhile fun x => x.isM || x.key == [44] || x.isIn [w!"and", w!"or"]
        (match r, list with
          | v :: q, _ => (v.isIn [w!"is", w!"be", w!"are", w!"remains", w!"becomes"] && (q.dropWhile (·.isIn light)).head?.any (·.isIn kinds)) ||
              v.isIn [w!"intersects", w!"intersect"] ||
              (v.isIn [w!"has", w!"have"] && (q.dropWhile fun x => x.isM || x.isIn counts).head?.any (·.isIn parts))
          | [], _ => false) ||
        (match list with
          | v :: q => v.isIn [w!"are", w!"be"] && (q.dropWhile (·.isIn light)).head?.any (·.isIn kinds)
          | [] => false) ||
        (match before with
          | o :: w :: q => (o.isIn [w!"of"] && isOf w.key q) || (o.isIn [w!"in"] && (w.isIn [w!"lies", w!"lie", w!"contained", w!"included"] ||
              (large && w.isIn [w!"number", w!"numbers", w!"integer", w!"integers", w!"rational", w!"rationals", w!"point", w!"points", w!"zero", w!"zeros", w!"root", w!"roots", w!"solution",
                w!"solutions"]))) ||
              (large && o.isIn [w!"on"] && w.isIn [w!"function", w!"functions", w!"distributed", w!"distribution", w!"uniform", w!"above", w!"below", w!"bijective", w!"surjective", w!"vanishes",
                w!"vanish"])
          | _ => false))
      here || go (i :: before) r
  go [] is

/-- Whether a sentence uses the symbol as a set: `$x\in I$`, `$I\cap J$`, `$\int_If(x)\,dx$`, `$\mathbf 1_I$`, `$f\colon I\to\mathbb{R}$`, `$\sup I$`, `$\bigcap_nI_n$`, `$I\ne\emptyset$`,
`the interval $I$`, `continuous on $I$`, `$I$ is open` (`LoosePair.isSetByWords`). A pair stands in none of these places. -/
def LoosePair.isSetIn (p : LoosePair) (toks : List PTok) : Bool :=
  let among : List Codes := [w!"subset", w!"subseteq", w!"subsetneq", w!"supset", w!"supseteq", w!"supsetneq", w!"cup", w!"cap", w!"setminus"]
  let isCmd (ws : List Codes) (t : Option Tok) : Bool := match t with | some (.cmd n) => ws.contains n | _ => false
  let nothing : List Codes := [w!"emptyset", w!"varnothing"]
  let equals (t : Option Tok) : Bool := t == some (.msym 61) || isCmd [w!"ne", w!"neq"] t
  -- (`before`: the tokens in front, the last one first)
  let asSet (before : List Tok) (r : List PTok) : Bool :=
    let next : Option Tok := r.head?.map (·.tok)
    let index : Bool := match before.dropWhile (· == .lbrace) with
      | .msym 95 :: q => isCmd [w!"int", w!"iint", w!"iiint", w!"oint"] q.head? || (match q with
        | .mnum 1 :: .cmd f :: _ | .rbrace :: .mnum 1 :: .lbrace :: .cmd f :: _ => [w!"mathbf", w!"mathbb", w!"mathrm", w!"boldsymbol", w!"bm"].contains f
        | _ => false)
      | _ => false
    let named : Bool := match before with
      | .mopen :: .word w :: .word d :: _ =>
        let (w, d) := (Grammar.lower w, Grammar.lower d)
        [w!"interval", w!"intervals"].contains w ||
        -- (not the verb, `and set $I\coloneqq(a,b)$`)
        ([w!"set", w!"sets"].contains w && [w!"the", w!"this", w!"these", w!"both", w!"each", w!"every", w!"two", w!"open", w!"closed", w!"bounded", w!"compact",
          w!"convex", w!"disjoint", w!"measurable"].contains d) ||
        (w == w!"on" && [w!"continuous", w!"differentiable", w!"increasing", w!"decreasing", w!"nondecreasing", w!"nonincreasing", w!"monotone", w!"convex",
          w!"concave", w!"constant", w!"affine", w!"linear", w!"integrable", w!"measurable", w!"bounded", w!"positive", w!"negative", w!"nonnegative",
          w!"nonpositive", w!"defined", w!"injective"].contains d)
      | _ => false
    -- (`$f\colon I\times J\to\mathbb{R}$`, `$f\colon\mathbb{R}\to I$`)
    let signature : Bool := (before.head? == some (.msym 58) && isCmd [w!"to", w!"times"] next) || (before.head? == some (.cmd w!"to") && before.contains (.msym 58))
    let isEmpty : Bool := (equals next && isCmd nothing ((r.drop 1).head?.map (·.tok))) || (equals before.head? && isCmd nothing (before.drop 1).head?)
    isCmd (w!"in" :: w!"notin" :: among) before.head? || isCmd among next || index || named || signature || isEmpty
  -- (behind `\sup` and `\bigcap_{n=1}^\infty`)
  let rec bare : Nat → List PTok → List PTok
    | 0, r => r
    | f + 1, r => match r with
      | u :: r' => if u.tok == .msym 95 || u.tok == .msym 94 then (match takeGroup r' with | some (_, q) => bare f q | none => r) else
          if [Tok.cmd w!"limits", .cmd w!"nolimits", .cmd w!"left", .msym 40].contains u.tok then bare f r' else r
      | [] => []
  let rec go : List Tok → List PTok → Bool
    | _, [] => false
    | before, t :: rest =>
      (t.math && ((match p.behind t rest with | some r => asSet before r | none => false) ||
        (isCmd [w!"sup", w!"inf", w!"bigcap", w!"bigcup"] (some t.tok) && match bare 6 rest with | u :: r => (p.behind u r).isSome | [] => false))) ||
      go (t.tok :: before) rest
  go [] toks || p.isSetByWords (items (sentenceBody toks))

/-- The definitions of a sentence whose formula can say two things: a pair, `$P=(1,2)$`, which is also the open interval, where no word of the sentence says
which of them is meant. -/
def loosePairs (toks : List PTok) : List LoosePair :=
  let is := items (sentenceBody toks)
  if has [w!"interval", w!"intervals"] is then [] else
  let parts : List (List PTok) := is.flatMap fun i => match i with | .mt ts => (commaParts (bodyOf ts)) | _ => []
  parts.filterMap fun b => do
    let (l, _, r) ← splitTop (fun t => t == .msym 61 || t == .cmd w!"coloneqq") b
    -- (`$D(\mathcal{C},\eta)=(\mathcal{C},\eta)$`: the symbol in front of its arguments, whatever these are)
    let h ← (defHead l).orElse fun _ =>
      if (l.getLast?.map (·.tok)) == some (.msym 41) then defHead (l.takeWhile fun t => t.tok != .msym 40) else none
    let (o, x, y, c) ← intervalOf (formulaOf 0 r)
    if o != 40 || c != 41 || endless x || endless y then none
    let sub : List Tok := h.sub.map (·.tok)
    let index : Codes := sub.flatMap fun t => match t with
      | .mvar c | .msym c | .csym c => [c]
      | .mnum n => (Nat.toDigits 10 n).map Char.toNat
      | .cmd n => Math.cmdKey n
      | _ => [0]
    let shown : Codes := h.key ++ (if sub.isEmpty then [] else if index.length == 1 then 95 :: index else 95 :: 123 :: index ++ [125])
    some { key := h.key, sub, args := l.any fun t => t.tok == .msym 40, name := h.key ++ (if sub.isEmpty then [] else 95 :: index), msg := w!"the value of $" ++ shown ++
      w!"$ can be a pair or the open interval with these ends, and no sentence says which. A pair as a value is not read: give its two numbers names of their own. For the interval, write the words (Let $I$ be the open interval $(a,b)$.)" }

/-- The symbols in small letters whose value a sentence writes as braces around one term: `f` of `$f(x)=\{x\}$`, `y` of `$y=\{2x\}$`. -/
def braceValues (toks : List PTok) : List Codes :=
  let small (k : Codes) : Bool := match k with
    | 92 :: w => Math.greekNames.contains w && w.head?.any fun c => 97 ≤ c && c ≤ 122
    | c :: _ => 97 ≤ c && c ≤ 122
    | [] => false
  let parts : List (List PTok) := (items (sentenceBody toks)).flatMap fun i => match i with | .mt ts => (commaParts (bodyOf ts)) | _ => []
  parts.filterMap fun b => do
    let (l, _, r) ← splitTop (fun t => t == .msym 61 || t == .cmd w!"coloneqq") b
    let h ← defHead l
    let ts ← Math.simplify (r.length + 1) r
    match ts with
    | .setl :: _ => if small h.key && (Math.looseBraces ts).any (fun inner => inner.length + 2 == ts.length) then some h.key else none
    | _ => none

/-- The symbols of the functions and sequences that a sentence gives a value which does not name their argument (`Let $f(x)=0$.`), each with the letters of
the argument, where nothing in the sentence says that it is meant for every argument. A letter that the sentence introduces with `let` says nothing of the
kind, `Let $x>0$ and let $f(x)=0$.` -/
def constantValues (toks : List PTok) : List (Codes × List Codes) :=
  let is := items (sentenceBody toks)
  let ranges : List Codes := [w!"for", w!"all", w!"every", w!"each", w!"any", w!"whenever", w!"if", w!"when", w!"where", w!"given"]
  let verbs : List Codes := [w!"let", w!"set", w!"put", w!"define", w!"write", w!"suppose", w!"assume", w!"consider", w!"fix", w!"take", w!"choose"]
  let ofVerb (j : Nat) : Bool := ((is.take j).reverse.find? fun i => i.isIn ranges || i.isIn verbs).any (·.isIn verbs)
  let named (k : Nat) (vs : List Codes) : Bool := (is.zipIdx).any fun (i, j) => j != k && match i with
    | .mt ts => (letters ts).any vs.contains && !ofVerb j
    | _ => false
  -- (`let` is the verb of the formula)
  let verb (k : Nat) : Bool := (((is.take k).reverse.find? fun i => i.isIn [w!"let", w!"set", w!"put", w!"define", w!"write", w!"suppose", w!"assume", w!"consider"]).map (·.key)) == some w!"let"
  (is.zipIdx).filterMap fun (i, k) => match i with
    | .mt ts => do
      let (l, e, r) ← splitTop isRelTok (bodyOf ts)
      let h ← defHead l
      let vs := letters (formulaOf 0 (h.args.map fun t => ⟨t, 0, true⟩)) ++ letters (formulaOf 0 h.sub)
      if e.tok != .msym 61 || vs.isEmpty || (letters (formulaOf 0 r)).any vs.contains || named k vs || !verb k then none
      some (h.key, vs)
    | _ => none

/-- What stands behind a name after its index, its marks and the exponent `-1` (`f_2'^{-1}(x)`: the parenthesis). -/
def behindName : Nat → List PTok → List PTok
  | 0, ts => ts
  | _, [] => []
  | f + 1, t :: rest =>
    if t.tok == .msym 95 then (match takeGroup rest with | some (_, r) => behindName f r | none => rest)
    else if t.tok == .msym 94 then (match takeGroup rest with
      | some (g, r) => if (unbrace g).map (·.tok) == [.msym 45, .mnum 1] || (unbrace g).all (fun u => u.tok == .cmd w!"prime") then behindName f r else t :: rest
      | none => t :: rest)
    else if t.tok == .msym 39 || [w!"left", w!"bigl", w!"Bigl", w!"biggl", w!"Biggl", w!"big", w!"Big"].any (t.tok == .cmd ·) then behindName f rest
    else t :: rest

/-- Words that join statements, where a formula writes them letter by letter. -/
def lineWords : List Codes := [w!"and", w!"or", w!"if", w!"iff", w!"for", w!"all", w!"any", w!"with", w!"when", w!"then", w!"such", w!"that", w!"where", w!"while", w!"hence", w!"thus", w!"so",
  w!"implies", w!"whenever", w!"every", w!"each", w!"some", w!"otherwise", w!"unless", w!"but", w!"not", w!"both", w!"either", w!"provided", w!"because", w!"since", w!"therefore", w!"plus",
  w!"minus"]

/-- The letters that stand side by side in the formulas of a sentence, run by run. -/
def letterRuns (toks : List PTok) : List (List PTok) :=
  toks.foldr (fun p acc => match p.tok, acc with
    | .mvar c, (q :: r) :: rest => if !Lex.isLetter c then acc else if q.pos == p.pos + 1 then (p :: q :: r) :: rest else [p] :: acc
    | .mvar c, acc => if Lex.isLetter c then [p] :: acc else acc
    | _, acc => acc) []

/-- The word that such letters spell. -/
def wordOfRun (r : List PTok) : Codes := r.filterMap fun p => match p.tok with | .mvar c => some c | _ => none

/-- The letters that the formulas of a sentence have only in words written letter by letter, `$x>1 and y>2$`, `$sin x>0$`, each with this word. -/
def spelledLetters (toks : List PTok) : List (Codes × Codes) :=
  let (words, others) := ((letterRuns toks).map wordOfRun).partition fun w => lineWords.contains w || Grammar.bareFunctions.contains w
  (words.flatMap fun w => (w.filter fun c => !others.any (·.contains c)).map fun c => ([c], w)).eraseDups

/-- The letters that a sentence calls functions itself: `$f\colon A\to B$`, `a function $f$`. -/
def calledFunctions (toks : List PTok) : List Codes :=
  let named := ((toks.zip (toks.drop 1)).filterMap fun (p, q) => match p.tok with
    | .mvar c => if q.tok == .cmd w!"colon" || q.tok == .msym 58 then some [c] else none
    | .cmd n => if isLetterCmd n && (q.tok == .cmd w!"colon" || q.tok == .msym 58) then some (Math.cmdKey n) else none
    | _ => none)
  let is := items toks
  named ++ ((is.zip (is.drop 1)).flatMap fun (i, j) => match j with
    | .mt ts => if i.isIn [w!"function", w!"functions", w!"map", w!"maps", w!"mapping"] then headLetters ts else []
    | _ => [])

/-- The letters `d` and `D` where a sentence writes them as the sign of a derivative or of a differential, `$\frac{d}{dx}f(x)$`, `$\frac{dy}{dx}$`, `$dy/dx$`, and in front of a function, `$df(x)$`,
`$Df=0$`. -/
def differentials (isFunction : Codes → Bool) (toks : List PTok) : List Codes :=
  let d (t : PTok) : Bool := t.tok == .mvar 100
  let letter (t : PTok) : Option Codes := match t.tok with
    | .mvar c => if Lex.isLetter c then some [c] else none
    | .cmd n => if isLetterCmd n then some (Math.cmdKey n) else none
    | _ => none
  if !toks.any (fun t => d t || t.tok == .mvar 68) then [] else
  let own := calledFunctions toks
  ((List.range toks.length).filterMap fun i => do
    let t ← toks[i]?
    if !(d t || t.tok == .mvar 68) then none
    let v : Codes := if d t then [100] else [68]
    let x ← (toks[i + 1]?).bind letter
    if isFunction x || own.contains x then some v else
    if !d t || i == 0 then none else
    -- (the denominator of a fraction, and what stands above it)
    let before := (toks.take i).reverse
    let above ← match (before.map (·.tok) : List Tok) with
      | .msym 47 :: _ => some ((before.drop 1).takeWhile fun t => match t.tok with
          | .mvar _ | .mnum _ | .cmd _ | .lbrace | .rbrace => true
          | .msym c => c == 94
          | _ => false)
      | .lbrace :: .rbrace :: _ => some ((before.drop 2).takeWhile fun t => t.tok != .cmd w!"frac" && t.tok != .cmd w!"dfrac" && t.tok != .cmd w!"tfrac" && t.tok != .mopen)
      | _ => none
    let above := (above.reverse.filter fun t => t.tok != .lbrace && t.tok != .rbrace)
    if above.head?.any d || (above.zip (above.drop 1)).any (fun (a, b) => d a && (letter b).isSome) then some v else none).eraseDups

/-- A word that joins statements and that a formula has between two terms, letter by letter with a space on both sides, `$x>1 and y>2$`: no product of numbers of the text is written so. -/
def spelledBetween (toks : List PTok) : Option Codes :=
  (letterRuns toks).findSome? fun r => do
    let w := wordOfRun r
    if !lineWords.contains w then none
    let a ← r.head?
    let z ← r.getLast?
    let before ← (toks.takeWhile (·.pos != a.pos)).getLast?
    let behind ← ((toks.dropWhile (·.pos != z.pos)).drop 1).head?
    let term (first : Bool) (t : Tok) : Bool := match t with
      | .mnum _ | .mvar _ | .msym 124 => true
      | .rbrace | .msym 41 | .msym 93 => first
      | .msym 40 => !first
      | .cmd n => isLetterCmd n || n == w!"infty" || (!first && [w!"frac", w!"tfrac", w!"dfrac", w!"sqrt", w!"left", w!"lvert", w!"sin", w!"cos", w!"log", w!"exp", w!"ln"].contains n)
      | _ => false
    if term true before.tok && term false behind.tok && before.pos + Spaces.length before < a.pos && z.pos + 1 < behind.pos then some w else none

/-- The names that a sentence writes only directly in front of parentheses, `f` in `If $f(2x)=1$, then $f(4x)=2$.`, without their indices and marks. -/
def onlyApplied (toks : List PTok) : List Codes :=
  let base (k : Codes) : Codes := k.takeWhile fun c => c != 95 && c != 39 && c != 94
  let here (k : Codes) (r : List PTok) : Codes × Bool := (base k, (behindName 4 r).head?.any (·.tok == .msym 40))
  let rec go : Nat → List PTok → List (Codes × Bool)
    | 0, _ => []
    | _, [] => []
    | f + 1, t :: rest => match t.tok with
      | .mvar c => here [c] rest :: go f rest
      | .msym c => if c != 95 && c != 94 then go f rest else match takeGroup rest with
        | some (g, r) => go f (unbrace g) ++ go f r
        | none => go f rest
      | .cmd n =>
        if Math.wFonts.contains n || n == w!"text" || n == w!"hat" then (match takeGroup rest with
          | some (g, r) =>
            let w := ((unbrace g).map symKey).flatten
            here (if [w!"mathrm", w!"operatorname", w!"text"].contains n then w else 92 :: n ++ [123] ++ w ++ [125]) r :: go f r
          | none => go f rest)
        else if isLetterCmd n then here (Math.cmdKey n) rest :: go f rest else go f rest
      | _ => go f rest
  let all := go (toks.length + 1) toks
  ((all.filter (·.2)).map (·.1)).eraseDups.filter fun k => !all.any fun (k', h) => k' == k && !h

/-- The symbols that a sentence writes with an argument or an index: `f` of `$f(x)$`, `E` of `$E_2(\rho)$`. -/
def appliedSymbols (toks : List PTok) : List Codes :=
  ((toks.zip (toks.drop 1)).filterMap fun (t, u) =>
    if t.math && !(symKey t).isEmpty && !isRelTok t.tok && (u.tok == .msym 40 || u.tok == .msym 95) then some (symKey t) else none).eraseDups

end Natural

end Leanify
