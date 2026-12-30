import Leanify.Natural

/-!
# Statements made of statements

What a sentence can claim, it can also assume, and use after `if`, on a side of `if and only if`
and after `such that`:

    Suppose that $f(x)>0$ for all $x\in S$, and that $a$ is positive whenever $b>2$.
    Then $a>1$ if and only if there is $x\in S$ such that $f(x)>1$ or $f(x)$ is negative.

This module splits a sentence at the words that join statements, has the grammar read each
statement as a sentence of its own, and puts the clauses together again. The words and the commas
decide how the statements are grouped (`docs/writing.md`, *Statements made of statements*):

* `and` and `or` without a comma join first, then `if`, `only if`, `unless` and `if and only if`,
  then what a comma separates. `and` beside `or` needs a comma (`A, or B and C`).
* A condition or a range at the end (`if C`, `for all $x\in X$`) is said of the statements before
  it that name a letter it introduces, from the first of them on.
* Where the words leave two groupings open, no reading is given, and the finding names the edit.
-/

namespace Leanify

namespace Compose

open Flex Natural Grammar

/-! ### The pieces -/

/-- Why there is no clause: the words are not read here, or they can be grouped in two ways (`msg` says so). -/
inductive Stop where
  | unread
  | unclear (msg : Codes)

abbrev R := Except Stop

def unread {α : Type} : R α := .error .unread
def unclear {α : Type} (msg : Codes) : R α := .error (.unclear msg)

def unclearAny : Codes :=
  w!"in a condition `any` can mean `some` or `every`: write `for every $x$` or `for some $x$`"

/-- `any` in a condition (`if $f(x)>0$ for any $x$`) gets a finding, but not the range `for any` behind `not` (`if $n$ is not divisible by $p$ for any
prime $p$`: by none of them). Where `any` says which object a letter is (`$x$ is any real number`) or stands under a negation in another way, the
condition is left to the other forms. -/
def checkAny (h : Items) : R Unit :=
  -- (`no`: the statement has a `not`)
  let rec go : Bool → Option Item → Items → R Unit
    | _, _, [] => .ok ()
    | no, p, i :: rest =>
      let ends : Bool := i.isIn [[44], [59], w!"if", w!"iff", w!"then", w!"that", w!"such"] || (i.isIn [w!"and", w!"or", w!"but"] && startsClause rest)
      if i.key != w!"any" then go ((no && !ends) || i.isIn [w!"not", w!"never", w!"cannot", w!"neither"]) (some i) rest else
      if no && p.any (·.key == w!"for") then go no (some i) rest else
      if p.any (·.isIn [w!"is", w!"are", w!"be", w!"not", w!"without", w!"have", w!"has", w!"contain", w!"no"]) then unread else unclear unclearAny
  go false none h

/-- Words that say that a statement follows from what stands before it. -/
def drawnWords : List (List Codes) := [ph!"hence", ph!"thus", ph!"therefore", ph!"consequently", ph!"so", ph!"in particular", ph!"in fact"]

def unclearDrawn : Codes :=
  w!"a consequence inside a condition (`and hence`, `so`) would be assumed with it: give it a sentence of its own, or write `and` alone if it is one more condition"

/-- A condition that draws a consequence, `if $x>1$ and hence $x^2>1$, then …`, assumes the first statement and claims the second one: it gets a finding. -/
def checkDrawn (h : Items) : R Unit :=
  let rec go : Option Item → Items → R Unit
    | _, [] => .ok ()
    | p, i :: rest =>
      let drawn : Bool := p.any (·.isIn [[44], [59], w!"and"]) && (match after drawnWords (i :: rest) with | some r => startsClause (dropComma r) | none => false)
      if drawn then unclear unclearDrawn else go (some i) rest
  go none h

def draws (h : Items) : Bool := match checkDrawn h with | .ok _ => false | .error _ => true

/-- How a statement is joined to the one before it (`list`: by a comma alone). -/
inductive Op where
  | list | and | but | or | iff | cond | only | unless | implies | imply
  deriving DecidableEq, Inhabited

def Op.isLink : Op → Bool
  | .list | .and | .but | .or => false
  | _ => true

inductive Kind where
  | all | some | cond | exist
  deriving DecidableEq

/-- What a phrase says of a letter that it introduces: whether it says what the letter is, by a noun or a set (`kind`), and whether it says something
besides, a bound or a condition (`more`). `counts`: the noun says more than that it is a real number (`integer`, `prime`); `words`: those of the phrase. -/
structure Given where
  letter : Codes
  kind : Bool := false
  more : Bool := false
  counts : Bool := false
  words : Items := []
  deriving Inhabited

/-- One condition on letters in force: the letters that it is about (`a` of `$a>b$`), all of its letters, its sort (`sortOf`), and the bounds that it gives (`boundsSaid`). -/
structure Cond where
  heads : List Codes
  letters : List Codes
  sort : Nat
  bounds : List (Codes × Natural.RangeSide) := []
  deriving Inhabited

/-- What is said of a statement in front of it or after it: a quantifier, a condition, `there is … such that`.
`own`: the letters it introduces; `names`: the other ones it names; `uses`: those with which it describes the ones it introduces, also where nothing
has introduced them so far (`n` of `for all integers $k>n$`); `large`: it holds from some place on (`for all sufficiently large $n$`). -/
structure Scope where
  kind : Kind := .all
  wrap : Clause → Clause := id
  own : List Codes := []
  names : List Codes := []
  uses : List Codes := []
  large : Bool := false
  /-- There are infinitely many such objects. -/
  many : Bool := false
  /-- `there is … with φ`, `there is … satisfying φ`: `φ` is an object of the word before it. -/
  object : Bool := false
  /-- It says how many such objects there are, or that there is none. -/
  counted : Bool := false
  /-- It says that there is no such object, exactly one, at most two, …: with one more condition on the objects this is another statement. -/
  capped : Bool := false
  /-- The words of a range after a statement. -/
  words : Items := []
  /-- The words of the subject of a statement (`every $x\in A$ is positive`), which say nothing of a further statement that does not name the object. -/
  subject : Bool := false
  /-- What it says of the letters that it introduces. -/
  given : List Given := []
  /-- The conditions on letters in force that it states, `If $a>1$ and $n$ is odd, …`, `for $a>1$`. -/
  conds : List Cond := []
  /-- A condition with `if`, `whenever` or `unless`. -/
  byIf : Bool := false
  /-- A range behind a statement and a comma. -/
  parted : Bool := false
  /-- Its words add it to what stands before, `if moreover $a<3$`. -/
  added : Bool := false
  /-- A statement of its own stands behind the condition, without a comma: `$f(x)>0$ whenever $x>0$ and that $f(0)=0$`. -/
  apart : Bool := false
  /-- The letters among `own` that are in force before the sentence, `$s$` of `there is a real number $s$ such that $A$` after `Let $s>2$.` -/
  older : List Codes := []
  hard : Bool := false

instance : Inhabited Scope := ⟨{}⟩

/-- Whether the order of the quantifiers matters: `for every $x$ …` with `… for some $y$` after it, not with `… for every $y$`. -/
def Scope.ordered (s t : Scope) : Bool :=
  let sort (u : Scope) : Nat := if u.large || u.many then 2 else if u.kind == .all then 0 else 1
  (s.kind == .all || s.kind == .some) && t.kind != .cond && !s.own.isEmpty && !t.own.isEmpty && (sort s != sort t || sort s == 2)

/-- A clause that is put together. `hard`: the forms of the grammar group the words differently or not at all. -/
structure Got where
  clause : Clause
  names : List Codes := []
  hard : Bool := false
  deriving Inhabited

def Scope.on (s : Scope) (g : Got) : Got :=
  { clause := s.wrap g.clause, names := (s.names ++ g.names.filter (!s.own.contains ·)).eraseDups, hard := s.hard || g.hard }

/-- A statement, with the word that joins it to the one before, what stands in front of it and what stands after it. -/
structure Run where
  op : Op := .and
  comma : Bool := false
  /-- It follows from what stands before it (`, so`, `, and hence`). -/
  drawn : Bool := false
  /-- `both`, `either` -/
  group : Items := []
  fronts : List Scope := []
  body : Items := []
  /-- A statement that is put together already. -/
  done : Option Got := none
  tail : Option Scope := none
  /-- It ends with a range of its own. -/
  closed : Bool := false
  /-- The word before the last statement of a list, where a range puts the end of the list together: `or` of `$B$ or $C$ for all $x$` in `$A$, $B$ or $C$ for
  all $x$`, a statement that the comma alone joins to `$A$`. -/
  lastOp : Option Op := none
  /-- `that` stands before it, and before what stands in front of it. -/
  that : Bool := false
  /-- `that` stands before it, behind what stands in front of it (`if $A$, then we have that $B$`). -/
  thatIn : Bool := false
  /-- Words that begin a statement and no condition stand before it, `it is clear that` (`announced`). -/
  told : Bool := false
  /-- Words stand before it that begin a statement as a rule, `we have`, `it follows that`. -/
  stated : Bool := false
  /-- It stands in one display with the statement before it and with the word that joins them. -/
  inside : Bool := false
  /-- The letters that it introduces again, where a phrase in front of an earlier statement of the sentence has introduced them: `x` of the second
  statement of `For every $x\in A$ we have $P$, and for every $x\in B$ we have $Q$`. -/
  again : List Codes := []
  /-- It stands behind `, with`, `$B$` of `$A$, with $B$ if $C$`, and goes on with the statement before the comma: what stands in front of that one is
  about it too, and its own range or condition is about it alone. -/
  goesOn : Bool := false
  /-- It stands behind `, with` and a range of the statement before it, or behind `, with` in the words of one statement (`behindWith`): `$B$` of
  `$A$ for $C$, with $B$ for $D$`. -/
  going : Bool := false
  /-- A condition that introduces no letter stood in front of it, and is put together with it already. -/
  conditioned : Bool := false
  deriving Inhabited

/-- Whether a condition that introduces no letter stands in front of a statement: `if $n$ is even, then $B$` behind `for every integer $n$`. -/
def Run.hasCondition (r : Run) : Bool :=
  let cs := r.fronts.filter (·.kind == .cond)
  r.conditioned || (!cs.isEmpty && cs.all (·.own.isEmpty))

/-- `parse` reads a sentence, given without its period. `known`: the letters in force, the constants and the names of the article; `vars`: the
variables among them; `constants`: the letters among them that are numbers. `reworded`: the sentence is one that the steps of `Natural` made. `lenient`: where the words can be grouped in two ways, one of
them is taken. The reading is then used for one thing alone: to know whether each statement of the sentence is read. `together`: the displays whose words
join statements, by their first and last places. `skeleton`: a statement without parts is its place alone, `sameGrouping`. `ofResult`: the letters that
the result has introduced before this sentence, `loose`: those of them that the condition of an earlier sentence has introduced (`if $x>0$, …`).
`own`: those that this sentence has introduced before the words that are read. `led`: what the phrases in front of the statement that is read, and in
front of the statements before it, say of the letters that they introduce; `earlier`: those of the statements before it alone. `held`, `heldEarlier`: so the
letters in force that a condition there is about. `goesOn`: the statement that is read stands behind `, with` (`Run.goesOn`). `hyp`: the statement is one of a
condition or an assumption. `objects`: the letters of the phrases `there is … such that` that it is a condition of. `olds`: the letters in force before
the sentence that a phrase `there is` in front of this statement or an earlier one introduces again (`Scope.older`). `start`: the words that are read are the
first ones of a claim. `indices`: the letters in force of which only the range of a definition speaks, `n` after `Let $a_n=\frac1n$ for $n\ge1$.` `domains`: the functions in force
with the domain that their signature names, `$f\colon[0,1]\to\mathbb{R}$`. `unread`: the letters that an earlier sentence introduces which is not read. -/
structure Env where
  parse : Items → Option Sent
  known : List Codes
  vars : List Codes
  constants : List Codes := []
  ofResult : List Codes := []
  loose : List Codes := []
  own : List Codes := []
  reworded : Bool := false
  lenient : Bool := false
  together : List (Nat × Nat) := []
  skeleton : Bool := false
  led : List Given := []
  earlier : List Given := []
  held : List Codes := []
  heldEarlier : List Codes := []
  goesOn : Bool := false
  hyp : Bool := false
  objects : List Codes := []
  olds : List Codes := []
  start : Bool := false
  indices : List Codes := []
  domains : List (Codes × MT) := []
  unread : List Codes := []

def Env.with (e : Env) (ls : List Codes) : Env := { e with known := ls ++ e.known, vars := ls ++ e.vars, own := ls ++ e.own }

/-- The letters that no phrase of the sentence binds: those in force, and the constants (`\pi` in `whenever $0<x<\pi$`). -/
def Env.settled (e : Env) : List Codes := e.vars ++ e.constants

/-- What is in force behind the phrase or the condition `s` in front of a statement. -/
def Env.under (e : Env) (s : Scope) : Env :=
  { (e.with s.own) with led := s.given ++ e.led.filter (fun g => !s.own.contains g.letter),
                        held := (s.conds.flatMap (·.heads) ++ e.held).filter (!s.own.contains ·) }

/-- What is in force for the statements inside a condition: the letters, and nothing of how the statements around it introduce theirs. -/
def Env.inside (e : Env) : Env := { e with led := [], earlier := [], held := [], heldEarlier := [], goesOn := false, hyp := true }

/-- Whether the end of `before` and the start of `rest` stand in one display. -/
def Env.inOne (e : Env) (before rest : Items) : Bool := match before.getLast?, rest.head? with
  | some i, some j => e.together.any fun (a, b) => a ≤ i.pos && i.pos ≤ b && a ≤ j.pos && j.pos ≤ b
  | _, _ => false

/-- Whether a statement joins some of its words with `and`, `or` or `nor` (`$a$ divides $b$ and $c$`): beside an equivalence a form of the grammar
may take what stands after them for a statement of its own. -/
def Run.joinsWords (r : Run) : Bool := has [w!"and", w!"or", w!"nor"] r.body

/-! ### Letters -/

/-- The letters that the first formula binds. -/
def bound (vars : List Codes) (is : Items) : List Codes := match is.find? (·.isM) with
  | some (.mt ts) => Natural.introduces { avoid := vars } ts
  | _ => []

/-- The letters that the first formula binds that is no part of a word: `T` of `every $n$-element subset $T$`, nothing of `every shortest $u$--$w$ path`. -/
def boundBy (vars : List Codes) (is : Items) : List Codes :=
  let dash (j : Option Item) : Bool := j.any (·.isIn [[45]])
  let rec go : Bool → Items → List Codes
    | _, [] => []
    | joined, i :: rest => match i with
      | .mt ts => if joined || dash rest.head? then go false rest else Natural.introduces { avoid := vars } ts
      -- (`every subset of $X$ is open` names `X`)
      | _ => if i.key == w!"of" && rest.head?.any (·.isM) then [] else go (dash (some i)) rest
  go false is

/-- The letters that the words of a statement bind: those of the first formula after `every`, `no`, `there is`. -/
def quantified (vars : List Codes) : Items → List Codes
  | [] => []
  | i :: rest =>
    (if i.isIn [w!"every", w!"each", w!"all", w!"any", w!"no", w!"some", w!"there", w!"exists", w!"exist", w!"many"] then boundBy vars rest else []) ++
      quantified vars rest

/-- The letters that a phrase names. The `n` of `there is a sequence $(a_n)$` is the index of the sequence, and none of them: a range behind it (`such that $a_n\ge0$ for
all $n$`) does not introduce it again. -/
def namedBy (q : Items) : List Codes := (q.flatMap fun i => match i with
  | .mt ts => (match Natural.sequenceLetter ts with | some a => [a] | none => Natural.letters ts)
  | _ => []).eraseDups

/-- The letters that a phrase introduces: those that nothing has named so far, and those that it binds, also if the article has given them a
meaning (`for every $\gamma\in\Gamma$` beside a map `\gamma_C`). -/
def Env.introduced (e : Env) (q : Items) : List Codes :=
  let bs := bound e.settled q
  (namedBy q).filter fun n => !e.known.contains n || bs.contains n

/-- The letters that the operators of a formula bind. -/
def bindersOf : Nat → MT → List Codes
  | 0, _ => []
  | f + 1, m => (match m with
    | .int _ _ _ w | .bigop _ w _ _ _ | .limit w _ _ | .image _ w _ => [w]
    | .mapsto p _ | .setOf p _ _ | .setCond p _ => MT.names 32 p
    | .quant _ vs _ _ => vs
    | _ => []) ++ m.children.flatMap (bindersOf f)

/-- The letters that stand in a formula only under an operator that binds them: `k` in `\sum_{k=1}^na_k`, `n` in `a_n\to0`, and `t` in `\int_0^1f(t)\,dt`, with the `d` of
the differential. The condition `if $f\ge0$ and $\int_0^1f(t)\,dt=0$` introduces neither of them. -/
def boundOnly (ts : List PTok) : List Codes :=
  let ops : List Codes := [w!"int", w!"sum", w!"prod", w!"lim", w!"limsup", w!"liminf", w!"sup", w!"inf", w!"max", w!"min", w!"bigcup", w!"bigcap", w!"mapsto", w!"to"]
  let b := bodyOf ts
  if !b.any (fun t => match t.tok with | .cmd n => ops.contains n | _ => false) then [] else
  match (Math.simplify (b.length + 1) b).bind fun ts => Grammar.readFormula ts <|> Grammar.seqLimitMT ts with
  | some m => let own := bindersOf 64 m; (Natural.letters ts).filter fun v => (v == w!"d" || own.contains v) && !standsFree v 64 m
  | none => []

/-- The letters that a statement names and does not bind, also not in a set (`$A\subseteq\{x\in\mathbb{R}:x>0\}$`), a sum or an integral. `$(a_n)$` names the sequence
`a`, and no index. -/
def freeIn (e : Env) (is : Items) : List Codes :=
  let q := quantified e.settled is
  let ls := is.flatMap fun i => match i with
    | .mt ts => (match Natural.sequenceLetter ts with
      | some a => [a]
      | none => let own := Natural.setLetters ts ++ boundOnly ts; (Natural.letters ts).filter (!own.contains ·))
    | _ => []
  ls.eraseDups.filter (!q.contains ·)

/-- The letters that a statement names, with those of what stands in front of it, without its range at the end. -/
def Run.names (e : Env) (r : Run) : List Codes :=
  let own := r.fronts.flatMap (·.own)
  let inner := match r.done with | some g => g.names | none => freeIn e r.body
  (r.fronts.flatMap (·.names) ++ inner.filter (!own.contains ·)).eraseDups

/-- Whether a statement names the letter `v` and binds it nowhere itself. A limit, a sum, an integral or a supremum of its formulas binds a letter,
`$\lim_{x\to\infty}f(x)=1$`, and so do its words, `$f(x)\to1$ as $x\to\infty$`, `$(a_n)$ converges to $0$`. -/
def Run.leaves (e : Env) (r : Run) (v : Codes) : Bool :=
  let rec tends : Items → Bool
    | [] => false
    | i :: rest => (i.key == w!"as" && match rest.head? with
        | some (.mt ts) => (splitTop (· == .cmd w!"to") (bodyOf ts)).any fun (x, _, _) => single (formulaOf 0 x) == some v
        | _ => false) || tends rest
  let formula (ts : List PTok) : Option MT :=
    let b := bodyOf ts
    (Math.simplify (b.length + 1) b).bind fun ts => Grammar.readFormula ts <|> Grammar.seqLimitMT ts
  (r.names e).contains v && (r.done.isSome || r.fronts.any (·.names.contains v) || (!tends r.body && r.body.any fun i => match i with
    | .mt ts => (Natural.letters ts).contains v && (Natural.sequenceLetter ts).isNone && (formula ts).all (standsFree v 64)
    | _ => false))

/-- The letters that nothing in the statements binds: no phrase in front of one of them and no range after one. -/
def newIn (e : Env) (rs : List Run) : List Codes :=
  let own := rs.flatMap fun r => (r.tail.map (·.own)).getD [] ++ r.fronts.flatMap (·.own)
  (rs.flatMap fun r => r.names e ++ (r.tail.map (·.names)).getD []).eraseDups.filter fun n => !e.known.contains n && !own.contains n

def meet (xs ys : List Codes) : Bool := xs.any ys.contains

/-- What a statement is that stands behind a condition of the statement `cur` and names `named`, but none of the letters `own` that this condition introduces. `some true`: a statement of its
own, `$f(0)=0$` of `Suppose that $f(x)>0$ if $x>0$ and $f(0)=0$.`, about the function of `cur`. `some false`: the words do not say it. `none`: one more condition. -/
def Env.beside (e : Env) (cur : Items) (own named : List Codes) : Option Bool :=
  let applied : Bool := named.any fun v => cur.any fun j => match j with | .mt ts => meet (Natural.argumentsOf [v] ts) own | _ => false
  if e.hyp && applied then some true else if e.hyp || applied || named.isEmpty then some false else none

/-- Whether the words are a predicate without a subject of its own: `cyclic`, `divisible by $3$` and `has no cycles` of `if $G$ is finite and cyclic`, `if $n$ is even and divisible by $3$`,
`if $G$ is connected and has no cycles`. It goes on with the condition before it. -/
def Run.noSubject (r : Run) : Bool :=
  let is := r.body.dropWhile (·.isIn [w!"not", w!"also", w!"both"])
  r.fronts.isEmpty && r.tail.isNone && r.done.isNone && !r.that && !r.stated && !(is.any fun i => match i with | .mt ts => isStatement ts | _ => false) &&
    match is with
    | i :: _ => !i.isM && (i.isIn verbWords || !has verbWords is)
    | [] => false

/-- Whether the statement is the second side of `implies`. -/
def Run.implied (r : Run) : Bool := r.op == .implies

/-- Whether the statement itself says that two statements are equivalent, `$A$ is equivalent to $B$`, `$A\iff B$`. -/
def Run.isEquivalence (r : Run) : Bool := r.done.isNone && match r.body with
  | [.mt ts] => (arrowsAsWords (bodyOf ts)).isSome && (withTop 0 (bodyOf ts)).any fun (p, top) => top && (arrowWords p.tok).any (·.length > 1)
  | is => (cut [ph!"equivalent to"] is).any fun (_, _, b) => match b with | .mt ts :: _ => isStatement ts | _ => false

/-- Whether the statement is a formula that is an implication, `$y>0\implies xy>0$`. -/
def Run.isArrow (r : Run) : Bool := r.done.isNone && r.fronts.isEmpty && r.tail.isNone && match r.body with
  | [.mt ts] => (arrowsAsWords (bodyOf ts)).isSome && (withTop 0 (bodyOf ts)).any fun (p, top) => top && arrowWords p.tok == some [w!"implies"]
  | _ => false

/-- Whether a statement says of one of the letters `vs` that two statements about it are equivalent, or that one implies the other: `$x>0\implies f(x)>0$`, `$f(x)>0$ is equivalent to $x>0$`,
`the conditions $f(x)>0$ and $x>0$ are equivalent`. (Not `$f(x)>0\iff x>0$`, which the forms of the grammar read as a statement about every `x`, whatever range stands behind the next
statement.) -/
def Run.links (r : Run) (vs : List Codes) : Bool :=
  let names (ts : List PTok) : Bool := meet (Natural.letters ts) vs
  match r.body with
  | [.mt ts] => !r.isEquivalence && (arrowsAsWords (bodyOf ts)).isSome && ((partsTop (fun p => (arrowWords p.tok).isSome) 0 [] (bodyOf ts)).filter fun q => names (formulaOf 0 q)).length > 1
  | is => has [w!"equivalent"] is && (is.filter fun i => match i with | .mt ts => isStatement ts && names ts | _ => false).length > 1

/-- Whether an implication stands behind other statements of a list: `A, B implies C`, `A, B, and C implies D`, `A, B implies C, and D`. The comma may stand
for `and` there. `os`: how the statements `bs` behind the first one follow. -/
def impliedBehind (os : List Op) (bs : List (List Run)) : Bool :=
  match bs.findIdx? fun b => (b.drop 1).any (·.op.isLink) || b.any (·.isArrow) with
  | some k => (os.take k).contains .list && (bs[k]?).any fun b => b.any (·.implied) || (b.length == 1 && b.any (·.isArrow))
  | none => false

/-- Whether a formula says in which set, or between which sets, its letters lie: `$x\in A$`, `$U\subseteq X$`, `$f\colon A\to B$`. Not
`$x\in\{1,2\}$`, which lists the values. -/
def placed (ts : List PTok) : Bool :=
  isSignature ts || match Flex.splitTop isRelTok (bodyOf ts) with
    | some (_, r, d) => [w!"in", w!"notin", w!"subset", w!"subseteq", w!"supset", w!"supseteq"].any (r.tok == .cmd ·) &&
        !(d.head?.any (·.tok == .csym 123) && !(d.any fun t => [Tok.msym 58, .msym 124, .cmd w!"mid", .cmd w!"colon"].contains t.tok))
    | none => false

/-- The letters that a formula is about: those of `Natural.headLetters`, else those in front of its first relation sign (`$x\ne0$`), else all. -/
def headsOf (ts : List PTok) : List Codes := match Natural.headLetters ts with
  | [] => match Flex.splitTop isRelTok (bodyOf ts) with
    | some (l, _, _) => if (lettersIn [fm 0 l]).isEmpty then Natural.letters ts else lettersIn [fm 0 l]
    | none => Natural.letters ts
  | ls => ls

/-- Whether two letters stand in the same places of a statement, as arguments of one function or as indices of one sequence: `x` and `y` of `$f(x)<f(y)$`, `m` and `n` of `$a_m<a_n$`. -/
def alike (x y : Codes) (is : Items) : Bool := is.any fun i => match i with
  | .mt ts => (Natural.letters ts).any fun g => let ls := Natural.argumentsOf [g] ts; ls.contains x && ls.contains y
  | _ => false

/-- The object of the existence `s` that the condition behind a later statement compares with a new letter, where the words do not say whether it is this object: `x` of `there is no $x$ with
$f(x)=0$, and $f(x)<f(y)$ whenever $x<y$`. Not of `there is $x$ with $f(x)=0$, and $f(y)>0$ whenever $y>x$`, nor `a` of `there is $a$ with $a>0$, and $f(x)>a$ whenever $a<x$`.
Behind `, or` and `if and only if` as behind `, and`. -/
def namedAgain (e : Env) (s : Scope) (u : Run) : Option Codes := do
  let t ← u.tail
  if !((u.comma && (u.op == .and || u.op == .or)) || u.op.isLink) || !u.fronts.isEmpty || t.kind != .cond then none
  let ts ← (((t.given.head?).map (·.words)).getD []).findSome? fun i => match i with | .mt ts => some ts | _ => none
  (Natural.letters ts).find? fun v => s.own.contains v && (u.names e).contains v && t.own.any fun w => w != v && (Natural.letters ts).contains w &&
    ((s.counted && (headsOf ts).contains v) || alike v w u.body)

/-- The sort of a statement as a condition: `0` a formula, `2` an object in a set, `3` the word for a formula (`positive`), `4` other words. -/
def sortOf (is : Items) : Nat :=
  let signs : List Codes := [w!"positive", w!"negative", w!"nonnegative", w!"nonpositive", w!"nonzero", w!"zero"]
  match is with
  | [.mt ts] => if placed ts then 2 else 0
  | _ => if is.any (·.isIn signs) && is.all (fun i => i.isM || i.isIn (signs ++ [w!"is", w!"are", w!"and", w!"both", w!"strictly"])) then 3 else 4

/-- What a condition says of single letters, as far as it bounds them: `$x>1$`, `$0<x<a$`, `$x$ is positive`. Nothing for alternatives, `$x\in\{1,2\}$`. -/
def boundsSaid (is : Items) : List (Codes × Natural.RangeSide) := match is with
  | [.mt ts] => (match Natural.sidesSaid ts with | some [a] => a | _ => [])
  | _ =>
    let sides : List Natural.RangeSide := if sortOf is != 3 then [] else if has [w!"positive"] is then [.above {} true] else if has [w!"negative"] is then [.below {} true]
      else if has [w!"nonnegative"] is then [.above {} false] else if has [w!"nonpositive"] is then [.below {} false] else []
    (lettersIn is).flatMap fun v => sides.map (v, ·)

/-- The condition of one formula with the letters `letters` in force. -/
def condOf (ts : List PTok) (letters : List Codes) : Cond := { heads := headsOf ts, letters, sort := sortOf [.mt ts], bounds := boundsSaid [.mt ts] }

/-- Whether the conditions `ds` of a later statement may be added to the conditions `cs` in front of an earlier one, `$x<5$` to `$x>1$`: they give another end for the same letter.
Not where no number fits both (`$x<0$`), nor where `ds` give the end of `cs` anew (`$0<x<5$`, `$x=2$`). -/
def addable (cs ds : List Cond) : Bool :=
  let first := cs.flatMap (·.bounds)
  let later := ds.flatMap (·.bounds)
  let apart (s t : Natural.RangeSide) : Bool := match s, t with
    | .above a _, .below b _ | .below b _, .above a _ => b.le a
    | _, _ => s.denies t
  !first.any (fun (v, s) => later.any fun (w, t) => v == w && apart s t) && first.any fun (v, s) =>
    let there := (later.filter (·.1 == v)).map (·.2)
    !there.isEmpty && match s with
      | .above .. => !there.any fun t => (match t with | .above .. | .equal _ => true | _ => false)
      | .below .. => !there.any fun t => (match t with | .below .. | .equal _ => true | _ => false)
      | _ => false

/-- Whether a condition takes the place of another one on the same letter: two formulas, two sets. -/
def sameSort (a b : Nat) : Bool := (a == b && a < 4) || (a == 3 && b == 0) || (a == 0 && b == 3)

/-- What the words `q` of a phrase say of the letters `own` that they introduce. -/
def givenBy (q : Items) (own : List Codes) : List Given :=
  let plain : List Codes := [w!"for", w!"all", w!"every", w!"each", w!"any", w!"some", w!"given", w!"other", w!"there", w!"is", w!"are", w!"exists", w!"exist", w!"a", w!"an"]
  let noun : Bool := (q.takeWhile (!·.isM)).any fun i => !i.isIn plain
  let more := has [w!"with", w!"such", w!"satisfying", w!"where"] q
  let counts : Bool := (q.takeWhile (!·.isM)).any fun i => !i.isIn (plain ++ [w!"real", w!"reals", w!"number", w!"numbers", w!"value", w!"values", w!"point", w!"points", w!"fixed", w!"arbitrary"])
  let formulas := q.filterMap fun i => match i with | .mt ts => some ts | _ => none
  own.map fun v => match formulas.find? fun ts => (Natural.headLetters ts).contains v with
    | some ts => { letter := v, kind := noun || placed ts || has [w!"in", w!"of", w!"on"] q, more := more || (hasTopRel (bodyOf ts) && !placed ts), counts, words := q }
    | none => { letter := v, kind := noun, more := true, counts, words := q }

/-- What the statements `rs` of a condition say of the letters `new` that it introduces. `kind`: what sort of object the letter is, `$n$ is an even integer`, `$x$ and $y$ are integers`; not
`$x$ is positive`. -/
def givenIn (e : Env) (rs : List Run) (new : List Codes) : List Given :=
  new.map fun v =>
    let about := rs.filter fun r => (r.names e).contains v
    let kind (r : Run) : Bool := match r.body with | [.mt ts] => placed ts | is => has [w!"a", w!"an", w!"are"] is
    { letter := v, kind := about.any kind, more := about.any (!kind ·) }

/-- Whether a range or a condition at the end says more of a letter that it introduces than what sort of object the letter is: `for all $x>1$`, `for all positive real numbers $x$`,
`for all $x\in[0,1]$`, `for some $x$`, `if $x>1$`; not `for all integers $x$` and `for all $x\in A$`. -/
def Scope.narrows (t : Scope) : Bool :=
  let signs : List Codes := [w!"positive", w!"negative", w!"nonnegative", w!"nonpositive", w!"nonzero", w!"odd", w!"even", w!"prime", w!"rational", w!"irrational", w!"small", w!"large"]
  let part (ts : List PTok) : Bool := placed ts && match Flex.splitTop isRelTok (bodyOf ts) with
    | some (_, _, d) => (d.head?.any fun p => [Tok.msym 40, .msym 91, .msym 93, .csym 123, .cmd w!"lbrace"].contains p.tok) ||
      d.any fun p => [Tok.msym 60, .msym 62, .cmd w!"setminus", .cmd w!"cap", .cmd w!"cup", .cmd w!"le", .cmd w!"leq", .cmd w!"ge", .cmd w!"geq", .cmd w!"ne", .cmd w!"neq"].contains p.tok
    | none => false
  -- (`if $n$ is an even integer`: the words stand behind the letter)
  let said (g : Given) : Items := if t.kind == .cond then g.words else g.words.takeWhile (!·.isM)
  !t.own.isEmpty && (t.kind == .some || t.given.any fun g => t.own.contains g.letter && (g.more || (said g).any (·.isIn signs) ||
    g.words.any fun i => match i with | .mt ts => (Natural.headLetters ts).contains g.letter && part ts | _ => false))

/-- The sets in which a phrase or a statement puts something: `A` of `for all $x\in A$`, `for every element $x$ of $A$`, `$x+1\in A$`. -/
def setsIn (is : Items) : List (List Tok) :=
  let rec behind : Items → List (List Tok)
    | i :: .mt ts :: r => (if i.isIn [w!"in", w!"of"] then [(bodyOf ts).map (·.tok)] else []) ++ behind (.mt ts :: r)
    | _ :: r => behind r
    | [] => []
  (is.filterMap fun i => match i with
    | .mt ts => if placed ts then (Flex.splitTop isRelTok (bodyOf ts)).map fun (_, _, d) => d.map (·.tok) else none
    | _ => none) ++ behind is

/-- The letters of a quantifier phrase that are not in front of the first relation of one of its formulas: `n` of `for all integers $k>n$ and all
integers $m>k$`. -/
def usesOf (q : Items) : List Codes :=
  let heads := q.flatMap fun i => match i with | .mt ts => Natural.headLetters ts | _ => []
  (lettersIn q).filter (!heads.contains ·)

/-- Whether the range `t` after the statement names a letter that the statement itself introduces (`every integer $n$ satisfies $k<n+1$ for every integer
$k<n$`): it is no range of the whole statement. -/
def Run.introduces (r : Run) (t : Scope) : Bool := meet (Natural.phraseLetters (r.group ++ r.body)) (t.names ++ t.uses)

/-- Whether the range `t` after the statement stands under the first words of the statement, so that it may not be put in front of it: `every integer $n$
satisfies $n<k$ for some integer $k$` has such a `k` for each `n`, and `some $x\in A$ satisfies $x\le y$ for every $y\in A$` one `x` for all the `y`. -/
def Run.above (r : Run) (t : Scope) : Bool :=
  let ranges : Bool := t.kind == .some || t.kind == .all || t.large
  match Natural.subjectKind (r.group ++ r.body) with
  | .plain => false
  | .each => t.kind == .some || t.large
  | .some => t.kind == .all || t.large || t.many
  | .count => ranges

/-- `for some $M>0$ and all $x\in A$` as two phrases, `for some $M>0$` and `for all $x\in A$` under it: one `M` for all the `x`. -/
def thenAll (q : Items) : Option (Items × Items) := do
  if !(q[1]?).any (·.key == w!"some") then none
  let all (i : Nat) : Bool := (q[i]?).any (·.isIn [w!"all", w!"every", w!"each"])
  let i ← (List.range q.length).find? fun i => i > 1 && (q[i]?).any (·.key == w!"and") && (all (i + 1) || ((q[i + 1]?).any (·.key == w!"for") && all (i + 2)))
  some (q.take i, say (posOf q) ph!"for" ++ q.drop (if all (i + 1) then i + 1 else i + 2))

/-! ### Frames

`for every element $x$ of $S$`, `if $x>0$` and `there is a prime $p$ such that` are read with a marker in place of the
statement, `For every element $x$ of $S$, $791=791$.`: the reading of the grammar around the marker is what the words say. -/

def markItem (pos : Nat) : Item :=
  let t (x : Tok) : PTok := ⟨x, pos, true⟩
  fm pos [t (.mnum 7), t (.mnum 9), t (.mnum 1), t (.msym 61), t (.mnum 7), t (.mnum 9), t (.mnum 1)]

def isMark (c : Clause) : Bool := match c with
  | .fact (.chain (.num a) [(.eq, .num b)]) | .holds (.chain (.num a) [(.eq, .num b)])
  | .scoped (.chain (.num a) [(.eq, .num b)]) [] none none => a == 791 && b == 791
  | _ => false

def plain (c : CClause) : Bool := c.cites.isEmpty && c.binds.isEmpty && c.defs.isEmpty && c.forDefs.isEmpty

/-- The hypotheses of a clause and the clause under them. -/
def peelIf : Nat → Clause → List Clause × Clause
  | 0, c => ([], c)
  | f + 1, c => match c with
    | .ifThen φ c => let (hs, c) := peelIf f c; (.fact φ :: hs, c)
    | .ifClause h c => let (hs, c) := peelIf f c; (h :: hs, c)
    | c => ([], c)

/-- The binders and the hypotheses that a frame puts around its marker. -/
def around (e : Env) (frame : Items) : Option (List Bind × List Clause) := match e.parse frame with
  | some (.claims .none binds [cl]) =>
    let (hs, c) := peelIf 8 cl.clause
    if plain cl && isMark c then some (binds, hs) else none
  | _ => none

/-- `c` in place of the marker of an existence clause. -/
def plug (c : Clause) : Nat → Clause → Option Clause
  | 0, _ => none
  | f + 1, x => if isMark x then some c else match x with
    | .thereIs b y => (plug c f y).map (.thereIs b)
    | .existsNP np u (some y) => (plug c f y).map fun y => .existsNP np u (some y)
    | .noneExist y => (plug c f y).map .noneExist
    | .aliased ps y => (plug c f y).map (.aliased ps)
    | .infinitelyMany np (some y) => (plug c f y).map fun y => .infinitelyMany np (some y)
    | .countSuch np m k (some y) => (plug c f y).map fun y => .countSuch np m k (some y)
    | .existsNPs nps ys => match ys.reverse with
      | y :: r => (plug c f y).map fun y => .existsNPs nps (y :: r).reverse
      | [] => none
    | _ => none

/-- The bound of `$x>M$ is a real number` about a letter that the statement introduces: it says no more than `$x>M$`. -/
def realBound : Clause → Option MT
  | .isA φ np false => match φ with
    | .chain (.id v) _ =>
      let ws : List Codes := np.map fun (c : Chunk) => match c with | .w w => w | _ => []
      if [[w!"a", w!"real", w!"number"], [w!"a", w!"real"]].contains ws && !Grammar.isIndexNamed v then some φ else none
    | _ => none
  | _ => none

/-- A binder of a hypothesis about new letters. -/
def newBind : Bind → Bind
  | .hyp b => b
  | b => b

def quantifies : Bind → Bool
  | .every .. | .noun _ => true
  | .many bs => bs.all fun b => match b with | .every .. | .noun _ | .ifCond _ => true | _ => false
  | _ => false

/-! ### The words between statements -/

/-- Words that open a statement and add nothing to it. -/
def openers : List (List Codes) := [ph!"that", ph!"we have that", ph!"we also have that", ph!"we have", ph!"we also have", ph!"one has that",
  ph!"one has", ph!"it holds that", ph!"it is true that"]

def opening (is : Items) : Items := (after openers is).getD is

/-- Whether the words before a statement end with `that`. -/
def thatAhead (is : Items) : Bool := openers.any fun p => p.getLast? == some w!"that" && starts p is

/-- Whether words that announce a statement stand here, `it is clear that`, `one easily checks that`: what follows them is claimed, and assumed nowhere. The second part:
so do words that may also stand in a condition, or that draw a consequence, `we have`, `it follows that`. -/
def announced (is : Items) : Bool × Bool :=
  let draw : List Codes := drawingWords ++ [w!"out", w!"this"]
  let words := announcements.filter fun p => (afterWords p is).isSome
  let had := (after (openers.filter (· != ph!"that")) is).isSome
  (!words.isEmpty && !words.any (·.any draw.contains) && !had, had || !words.isEmpty)

/-- Words after `and`, `but` or a semicolon that say how the next statement follows, and add nothing to it. -/
def linkFillers : List (List Codes) := [ph!"in addition", ph!"in particular", ph!"in fact", ph!"hence", ph!"thus", ph!"therefore", ph!"consequently",
  ph!"also", ph!"moreover", ph!"furthermore", ph!"so", ph!"similarly", ph!"likewise", ph!"additionally", ph!"finally"]

def afterFillers (is : Items) : Items := dropComma ((after linkFillers (dropComma is)).getD (dropComma is))

def afterLink (is : Items) : Items := opening (afterFillers is)

/-- Whether a statement starts here, also one with a condition or a quantifier phrase in front. -/
def startsStatement (is : Items) : Bool :=
  startsClause is || match is with
    | .wd w _ :: rest => ([w!"whenever", w!"when", w!"unless", w!"provided", w!"assuming"].contains w && verbAhead rest) ||
        (w == w!"for" && rest.head?.any (·.isIn [w!"all", w!"every", w!"each", w!"any", w!"some"]) &&
          (match cut [[[44]]] rest with | some (_, _, r) => startsClause (opening r) | none => false))
    | _ => false

/-- The first of the phrases that the pieces start with, and what follows it. -/
def firstOf (ps : List (List Codes)) (is : Items) : Option (List Codes × Items) :=
  (ps.find? (starts · is)).map fun p => (p, is.drop p.length)

/-- Words that can end the statement before them. -/
def enders : List Codes := [[44], w!"for", w!"if", w!"iff", w!"and", w!"or", w!"but", w!"while", w!"whereas", w!"whenever", w!"when", w!"provided",
  w!"as", w!"so", w!"hence", w!"thus", w!"therefore", w!"consequently", w!"assuming", w!"given", w!"in", w!"once", w!"unless", w!"only", w!"exactly", w!"precisely", w!"just", w!"implies", w!"imply"]

/-- Whether `and` or `or` joins the statement `cur` to the one that `r` starts with. Not between two parts of one subject, nor before a
statement about what the words of `cur` bind (`every $x\in S$ satisfies $x>0$ and $x<1$`: two objects of the verb; `$B$ is empty` is none). -/
def joins (e : Env) (cur r : Items) : Bool :=
  let here := r.takeWhile fun i => i.key != [44]
  !oneSubject [] cur r && !meet (quantified e.settled cur) (freeIn e here) &&
    !(cur.head?.any (·.isIn [w!"every", w!"each", w!"no", w!"all", w!"some", w!"any"]) && (cur.getLast?).any (·.isM) &&
      (cur.dropLast.getLast?).any (·.isIn [w!"satisfies", w!"satisfy"]) && r.head?.any fun i => match i with | .mt ts => isStatement ts | _ => false)

/-- The words behind `with` where they are a statement with a condition or a range of its own, `$B$ if $C$`, `$B$ and $C$ for $x\ge1$`. Behind a comma it
goes on with the statement before it, `$A$, with $B$ if $C$`, and the condition is one of `B` alone. -/
def givenWith (is : Items) : Option Items :=
  let rec stated : Nat → Items → Bool
    | f + 1, .mt ts :: rest => isStatement ts && (rest.head?.any (·.key == w!"for") ||
        (ph!"when and only when" :: ph!"only if" :: ph!"only when" :: ph!"unless" :: Natural.iffWords ++ Natural.conditionWords).any (starts · rest) ||
        (after [ph!"and"] rest).any (stated f))
    | _, _ => false
  (after [ph!"with"] is).filter (stated 8)

/-- The word at the start of `is` that joins the statement `cur` to the next one: the word, whether a comma stands before it, and what
follows it. `closed`: a range ends `cur`. -/
def connective (e : Env) (closed : Bool) (cur is : Items) : Option (Op × Bool × Items) :=
  let comma := is.head?.any (·.key == [44])
  let r := dropComma is
  if !closed && !startsClause cur then none else
  if endsEven cur || (cur.getLast?).any (·.isIn [w!"not", w!"as", w!"except", w!"case", w!"and", w!"or", w!"but", w!"that", w!"than", w!"just",
      w!"only", w!"exactly", w!"precisely", w!"at", w!"such"]) then none else
  let go (op : Op) (x : Items) : Option (Op × Bool × Items) :=
    if startsStatement (afterLink x) then some (op, comma, afterFillers x) else none
  match after (ph!"when and only when" :: iffWords) r with
  | some x => go .iff x
  | none =>
  match after [ph!"only if", ph!"only when"] r with
  | some x => go .only x
  | none =>
  match after [ph!"unless"] r with
  | some x => go .unless x
  | none =>
  match after conditionWords r with
  | some x => go .cond x
  | none =>
  match (if comma then none else after [ph!"implies that", ph!"implies"] r) with
  | some x => go .implies x
  | none =>
  match (if comma then none else after [ph!"imply that", ph!"imply"] r) with
  | some x => go .imply x
  | none =>
  match after ([ph!"and", ph!"but"] ++ if comma then [ph!"while", ph!"whereas"] else []) r with
  | some x =>
    -- (`every $x\in A$ satisfies $P$ and hence $Q$`, where another `x` is in force: a statement of its own)
    let drawn : Bool := (after drawnWords (dropComma x)).isSome && (Natural.phraseLetters cur).any e.vars.contains
    if closed || drawn || joins e cur (afterLink x) then go (if !comma && r.head?.any (·.key == w!"but") then .but else .and) x else none
  | none =>
  -- (`$A$ if $B$, so $C$`: `C` follows from all that stands before it. So too `$A$ if and only if $B$, in particular $C$`, and `, so that $C$` behind a statement, and not where it says what an
  -- object is, `there is $y>0$, so that …`)
  let soThat : Bool := starts ph!"so that" r
  let such : Bool := e.hyp || has [w!"there", w!"exists", w!"exist", w!"some", w!"choose", w!"take", w!"find", w!"let", w!"such"] cur
  match (if comma && !(soThat && such) then after [ph!"hence", ph!"thus", ph!"therefore", ph!"consequently", ph!"so that", ph!"so", ph!"in particular"] r else none) with
  | some x => if closed || joins e cur (afterLink x) then go .and x else none
  | none =>
  match after [ph!"or"] r with
  -- (`$A$, or hence $B$` says nothing)
  | some x => if (after drawnWords x).isSome then none else if closed || joins e cur (afterLink x) then go .or x else none
  | none =>
  match (if comma && !closed then givenWith r else none) with
  -- (not where `A` introduces what `B` is about: `$S$ contains a number $x$, with $x>1$ if $2\in S$`)
  | some x =>
    let new := quantified e.settled cur ++ Natural.phraseLetters cur ++ Natural.announced (fun _ => true) cur
    if !oneSubject [] cur x && !meet new (freeIn e (x.takeWhile (·.key != [44]))) then some (.and, true, x) else none
  | none =>
    -- (`Suppose that A, that B, and that C`)
    let r' := if r.head?.any (·.key == w!"that") then r.drop 1 else r
    if comma && (closed || joins e cur r') && startsClause r' then some (.list, true, r) else none

/-! ### Quantifiers -/

/-- Whether the words of a noun phrase are none of a condition: the grammar takes every word after the noun, and says later that it does not know it. In `every function $f$ with $f(x)>0$ if
$x>0$` it takes `if $x>0$` for a condition of the whole statement. -/
def isNounPhrase (np : List Chunk) : Bool :=
  !(np.any fun c => match c with | .w w => w == w!"if" | _ => false) && !(np.takeWhile fun c => match c with | .w w => w != w!"with" && w != w!"satisfying" | _ => true).any fun c => match c with
    | .w w => [w!"such", w!"or", w!"if", w!"we", w!"there", w!"which", w!"holds", w!"hold"].contains w
    | _ => false

def nounPhrases : Bind → Bool
  | .noun np => isNounPhrase np
  | .many bs => bs.all fun b => match b with | .noun np => isNounPhrase np | _ => true
  | _ => true

/-- `for infinitely many integers $k>2$` as what it says of a statement: `there are infinitely many integers $k>2$ such that …`. -/
def manyPhrase (e : Env) (q : Items) : Option Scope := do
  let r ← after [ph!"for infinitely many"] q
  if has [w!"and", w!"or", w!"all", w!"every", w!"each", w!"some", w!"we", w!"there", [44]] r then none
  let pos := posOf q
  let c ← match e.parse (say pos ph!"there are infinitely many" ++ r ++ say pos ph!"such that" ++ [markItem pos]) with
    | some (.claims .none [] [cl]) => if plain cl then some cl.clause else none
    | _ => none
  let _ ← plug .absurd 8 c
  let own := e.introduced r
  if own.isEmpty then none
  some { kind := .some, many := true, own, names := (namedBy r).filter (!own.contains ·), uses := usesOf r, wrap := fun x => (plug x 8 c).getD .absurd,
         given := own.map fun v => { letter := v, kind := true, more := true } }

/-- The phrase `for all subsets $A$ and $B$ of a set $X$`, whose last words introduce the object `X` too, as the condition `if $A$ and $B$ are subsets of a set $X$`: with
several letters the grammar reads such a noun phrase behind `are` alone. -/
def severalOf (e : Env) (q : Items) : Option Items := do
  let np ← after [ph!"for all", ph!"for any", ph!"for every", ph!"for each"] q
  let [l] ← Natural.letOf { avoid := e.known } (posOf q) true np | none
  let i ← l.findIdx? (·.key == w!"be")
  let objs := (l.take i).drop 1
  if (namedBy objs).length < 2 then none
  some (say (posOf q) ph!"if" ++ objs ++ say (posOf q) ph!"are" ++ l.drop (i + 1))

/-- The quantifier phrase `q` (`for all $x\in X$ with $x>0$`) as what it says of a statement, as the grammar reads it. A condition on letters in
force, `for $x\ne0$`, is one of the statement; `for all $x\ne0$` would bind the letter again, and is left to the forms of the grammar. -/
def phraseAlone (e : Env) (q : Items) : Option Scope :=
  if starts ph!"for infinitely many" q then manyPhrase e q else
  -- (`for some $n<m$`: both letters)
  let q := if starts ph!"for some" q then (allNamed e.known [] q).getD q else q
  let pos := posOf q
  -- (`for $ab>0$`, `for $\lvert c\rvert<1$`: no phrase of the grammar, and a condition as `for $c>0$` is, where all its letters are in force)
  let given : Option Scope := match q with
    | [f, .mt ts] => if f.key != w!"for" || !isStatement ts || (Natural.letters ts).isEmpty || !(Natural.letters ts).all e.known.contains then none else
      match e.parse [.mt ts] with
      | some (.claims .none [] [cl]) =>
        if plain cl then some { kind := .cond, wrap := .ifClause cl.clause, names := Natural.letters ts, conds := [condOf ts (Natural.letters ts)] }
        else none
      | _ => none
    | _ => none
  let (some_, q') : Bool × Items := match q with
    | f :: s :: r => if s.key == w!"some" then (true, f :: say pos ph!"every" ++ r) else (false, q)
    | _ => (false, q)
  let frame : Option (List Bind × List Clause) := (around e (q' ++ say pos ph!"," ++ [markItem pos])).orElse fun _ => if some_ then none else do
    let h ← severalOf e q'
    let (bs, hs) ← around e (h ++ say pos ph!"," ++ [markItem pos])
    some (bs.map newBind, hs)
  match frame with
  | none => given
  | some (bs, hs) =>
    -- (`for $a>1$` of a constant `a` of the article is a condition)
    let binds := (q[1]?).any (fun i => !i.isM) || (match q.find? (·.isM) with | some (.mt ts) => ts.any (·.tok == .cmd w!"in") | _ => false)
    let ls := namedBy q
    let own := if binds then e.introduced q else ls.filter (!e.known.contains ·)
    let names := ls.filter (!own.contains ·)
    let large := has [w!"sufficiently", w!"enough"] q
    let uses := usesOf q
    if bs.isEmpty || !bs.all nounPhrases then none else
    if own.isEmpty then
      match some_, q.filter (·.isM), e.parse (q.filter (·.isM)) with
      | false, [.mt ts], some (.claims .none [] [cl]) =>
        if isStatement ts && plain cl && q.all (fun i => i.isM || i.isIn [w!"for"]) then
          some { kind := .cond, wrap := .ifClause cl.clause, names, conds := [condOf ts names], hard := true }
        else none
      | _, _, _ => none
    else if some_ then
      some { kind := .some, own, names, uses, large, given := givenBy q own,
             wrap := fun c => bs.foldr Clause.thereIs (if hs.isEmpty then c else .both (hs ++ [c])) }
    else some { own, names, uses, large, given := givenBy q own, wrap := fun c => bs.foldr Clause.under (hs.foldr Clause.ifClause c) }

/-- A quantifier phrase, also `for some $M>0$ and all $x\in X$`. -/
def phrase (e : Env) (q : Items) : Option Scope :=
  match thenAll q with
  | none => phraseAlone e q
  | some (a, b) => do
    let s ← phraseAlone e a
    let t ← phraseAlone (e.with s.own) b
    if s.own.isEmpty || t.own.isEmpty || t.kind != .all || meet s.own t.own then none
    let names := (s.names ++ t.names.filter (!s.own.contains ·)).eraseDups
    let uses := s.uses ++ t.uses.filter (!s.own.contains ·)
    some { kind := .some, own := s.own ++ t.own, names, uses, large := t.large, given := s.given ++ t.given, wrap := fun c => s.wrap (t.wrap c),
           hard := s.hard || t.hard }

/-- The words between the object of a phrase and its condition. -/
def conditionLinks : List (List Codes) := [ph!"such that", ph!"with", ph!"satisfying", ph!"for which"]

/-- A quantifier phrase as what it says of a statement. A condition that the grammar does not read there (`for every element $x$ of $S$ such that
$x$ is positive`) is read as a statement, by `cond`. -/
def quantifier (cond : Env → Items → Option Got) (e : Env) (q : Items) : Option Scope :=
  -- (`for every $x$ with $x>1$, and hence $x^2>1$, …`: the words after `hence` are no condition of `x`)
  if draws q then none else
  (phrase e q).orElse fun _ => do
    let i ← (List.range q.length).find? fun i => i > 1 && (after conditionLinks (q.drop i)).any startsStatement
    let r ← after conditionLinks (q.drop i)
    let s ← phrase e (q.take i)
    if s.own.isEmpty then none
    let g ← cond (e.with s.own) r
    some { s with
      names := (s.names ++ g.names.filter (!s.own.contains ·)).eraseDups
      given := s.given.map fun v => { v with more := true, words := q }
      wrap := fun c => s.wrap (match s.kind with | .some => .both [g.clause, c] | _ => .ifClause g.clause c)
      hard := s.hard || g.hard }

def rangeWords : List Codes := [w!"all", w!"every", w!"each", w!"any", w!"some"]

/-- `sufficiently large $n$`, `small enough $x>0$` behind `for`: the same as with `all`. -/
def sized (is : Items) : Bool := [ph!"sufficiently", ph!"large enough", ph!"small enough"].any (starts · is)

def unclearRange : Codes :=
  w!"the condition after `and` at the end names no letter of the range before it: it may be one more condition of the range or a further statement. Put the range first (For all $x\\in X$, …), or put a comma before `and`"

/-- `$f(x)\le f(y)$ for all $x,y\in\mathbb{R}$ with $x\le y$ or $f(s)\ge f(t)$ for all $s,t\in\mathbb{R}$ with $s\le t$`. -/
def unclearRangeOr : Codes :=
  w!"the statement after `or` at the end names no letter of the range before it and has a range or a condition of its own: it may be an alternative in the condition of the first range, or one of the whole statement. " ++
    w!"Put a comma before `or` for an alternative of the whole statement, or put the first range in front (For all $x$ with $C$ or $D$ for all $y$, we have $A$)"

/-- `$f(x)\ge2$ for all $x\in\mathbb{R}$ with $x\ge1$ or $f(0)=1$`. -/
def unclearRangeElse : Codes :=
  w!"the condition after `or` at the end names no letter of the range before it: it may be one more alternative in the condition of the range, or an alternative of the whole statement. " ++
    w!"Put the range first (For all $x\\in X$, …), or put a comma before `or`"

/-- The number of the first items of a range at the end whose commas are those of its list of letters, `for all real numbers $a$, $b$ and $c$`; `0` where it has no such list. -/
def listOfRange (is : Items) : Nat :=
  let letter (i : Item) : Bool := match i with | .mt ts => (Natural.single ts).isSome | _ => false
  let rec go : Nat → Nat → Items → Nat
    | 0, n, _ => n
    | f + 1, n, r =>
      let w := (after [ph!", and", ph!",", ph!"and"] r).getD []
      if w.head?.any letter then go f (n + (r.length - w.length) + 1) (w.drop 1) else n
  match is.findIdx? (·.isM) with
  | none => 0
  | some p =>
    if !(is[p]?).any letter || has [[44], [59]] (is.take p) then 0 else
    let n := go is.length (p + 1) (is.drop (p + 1))
    -- (`$x>0$ for all $x$, $a$ and $b$ are positive`)
    if has [[44]] (is.take n) && !(is[n]?).any (fun i => i.isM || i.isIn verbWords) then n else 0

/-- The letters that a range takes from its set, `x` of `for all $x\in[a,b]$`, where the set names others that nothing has introduced (`own`: the new letters of the range), `a` and `b`. A
statement beside the range that names those alone is not about its `x`. None for other ranges, nor for a bound, which may be about both of its letters (`for all $x<y$`). -/
def elementsOf (own : List Codes) (q : Items) : List Codes :=
  let head := q.takeWhile fun i => !i.isIn [w!"with", w!"such", w!"satisfying"]
  if head.any (fun i => match i with | .mt ts => isStatement ts && !ts.any (·.tok == .cmd w!"in") | _ => false) then [] else
  let xs := ((Natural.phraseNames head).map (·.1)).filter own.contains
  if own.all xs.contains then [] else xs

/-- The finding about `$f(x)\le1$ for all $x\in[0,M]$ and $M>0$` where nothing has introduced `M`. -/
def unclearOuter (v : Codes) : Codes :=
  w!"the range names $" ++ v ++ w!"$, so that the words do not say whether the formula behind it is a second range or a condition of its own: introduce $" ++ v ++
    w!"$ in a sentence before (Let $" ++ v ++ w!"$ be a real number.), or say what $" ++ v ++ w!"$ is in front of the statement with the range"

/-- A range after a statement, `for all $x\in X$ with $x>0$`, and what follows it: as many words as the grammar reads as one range. -/
def rangeAt (cond : Env → Items → Option Got) (e : Env) (is : Items) : R (Option (Scope × Items)) :=
  match is with
  | f :: s :: _ =>
    if f.key != w!"for" || !(s.isM || s.isIn rangeWords || starts ph!"for infinitely many" is || sized (is.drop 1)) then .ok none else
    let list := listOfRange is
    let here := is.take list ++ (is.drop list).takeWhile fun i => !i.isIn [[44], [59], w!"if", w!"iff", w!"whenever", w!"when", w!"unless", w!"provided", w!"then", w!"only",
      w!"precisely", w!"exactly", w!"implies", w!"imply"]
    -- (`Suppose that $a=bk$ for some integer $k$ and that $c>0$.`: `and that` begins the next part)
    let here := here.take (((List.range here.length).find? fun j => (here[j]?).any (·.isIn [w!"and", w!"or", w!"but"]) && (is[j + 1]?).any (·.key == w!"that")).getD here.length)
    let ends := here.length :: ((List.range here.length).reverse.filter fun j => j > 1 && (here[j]?).any (·.isIn [w!"and", w!"or", w!"but"]))
    -- (`for all real numbers $x$ with $x>3$ and $B$ is not empty`: a clause in words that names no `x` is no object of `with`)
    let apart (s : Scope) (q : Items) : Bool := match cutLast [ph!"and", ph!"or", ph!"but"] q with
      | some (a, _, x) => has [w!"with", w!"satisfying"] a && !has [w!"such"] a && startsStatement x && x.any (·.isIn verbWords) && !meet s.own (freeIn e x)
      | none => false
    -- (`if $a\le b+\varepsilon$ for all $\varepsilon>0$ and $b\le a$, then …`: a formula whose first letter has been introduced before is a condition of its own)
    let second (j : Nat) : Option (Scope × Nat) := do
      if j < 2 || !(here[j]?).any (·.key == w!"and") || has [w!"with", w!"satisfying", w!"such"] (here.take j) then none
      let some (.mt ts) := here[j + 1]? | none
      if !isStatement ts || (headsOf ts).isEmpty || !(headsOf ts).all fun v => (e.hyp && e.known.contains v) || e.objects.contains v then none
      let s ← quantifier cond e (is.take j)
      -- (`$f(x)\ge0$ for all $x\in(a,b)$ and $f(b)=0$` about a new `b`)
      let xs := elementsOf s.own (is.take j)
      if s.own.isEmpty || meet (if xs.isEmpty then s.own else xs) (lettersIn [.mt ts]) then none else some (s, j)
    -- (`$f(x)\le f(y)$ for all $x,y\in\mathbb{R}$ with $x\le y$ or $f(s)\ge f(t)$ for all $s,t\in\mathbb{R}$ with $s\le t$`: the last statement names no letter of the first range and has one
    -- of its own)
    let further (j : Nat) : Option (Codes × Scope × Nat) := do
      let w ← here[j]?
      if j < 2 || !w.isIn [w!"and", w!"or", w!"but"] || !has [w!"with", w!"satisfying", w!"such"] (here.take j) then none
      let x := here.drop (j + 1)
      let i := (x.findIdx? (·.key == w!"for")).getD x.length
      if !startsStatement (x.take i) then none
      let s ← quantifier cond e (is.take j)
      if s.own.isEmpty || meet s.own (lettersIn x) then none
      -- (`… or $f(s)>0$ whenever $s>1$`: the letters of its condition)
      let own ← if i < x.length then (quantifier cond e (x.drop i)).map (·.own) else match is.drop here.length with
        | c :: .mt ts :: _ => if !c.isIn [w!"if", w!"whenever", w!"when", w!"unless"] || meet s.own (Natural.letters ts) then none else
          some ((Natural.letters ts).filter fun v => (lettersIn x).contains v && !e.known.contains v)
        | _ => none
      if own.isEmpty then none
      some (if w.key == w!"or" then unclearRangeOr else unclearRange, s, j)
    match (List.range here.length).findSome? second with
    | some (s, j) => .ok (some ({ s with words := is.take j }, is.drop j))
    | none =>
    match (List.range here.length).findSome? further with
    | some (msg, s, j) => if e.lenient then .ok (some ({ s with words := is.take j }, is.drop j)) else unclear msg
    | none =>
    match ends.findSome? fun j => (quantifier cond e (is.take j)).bind fun s => if apart s (is.take j) then none else some (s, j) with
    | none => .ok none
    | some (s, j) =>
      let last : Items := match cutLast [ph!"and", ph!"or"] (is.take j) with | some (_, _, x) => x | none => []
      -- (`such that $x>3$ and every $y\in B$ is negative`: the last words name `B` alone, `y` is their own)
      let states := startsStatement last && last.any (·.isIn verbWords)
      -- (`with $x\le y$ and $f(s)\le1$ for all $s<0$`: the `s` of the last words is their own too, and not the `x` of `or $f(s)>0$ for all $s>x$`)
      let ls := if states || has [w!"for"] last then freeIn (e.with s.own) last else lettersIn last
      -- (`for all $x>0$ and all $n\ge1$`: a range of its own, also where an `n` is in force. `for all $x>0$ and $n\ge1$` after `Let $a_n=\frac1n$ for $n\ge1$.`)
      let ranges : Bool := !states && (last.head?.any (·.isIn [w!"all", w!"every", w!"each", w!"any"]) || match last with
        | [.mt ts] => !(headsOf ts).isEmpty && (headsOf ts).all e.indices.contains
        | _ => false)
      -- (`for all real numbers $a$ and $b$` where a `b` is in force: a letter alone is no condition, and the range introduces it again)
      let bare : Bool := match last with | [.mt ts] => (singles ts).any (!·.isEmpty) | _ => false
      -- (`for all $x\in[0,M]$ and $M>0$` about a new `M`)
      let outer : Option Codes := match cutLast [ph!"and"] (is.take j), last with
        | some (a, _, _), [.mt ts] =>
          let own := e.introduced a
          let xs := elementsOf own a
          -- (not `$f(b)=0$`, which is no range)
          if xs.isEmpty || !isStatement ts || meet xs (Natural.letters ts) || !(headsOf ts).all own.contains then none else (headsOf ts).head?
        | _, _ => none
      if let some v := (if e.lenient then none else outer) then unclear (unclearOuter v) else
      if !s.own.isEmpty && (states || !ls.isEmpty) && ls.all e.known.contains && !(has [w!"for"] last && ls.any s.own.contains) && !ranges && !bare && !e.lenient then
        unclear (if (is[j - last.length - 1]?).any (·.key == w!"or") then unclearRangeElse else unclearRange)
      else .ok (some ({ s with words := is.take j }, is.drop j))
  | _ => .ok none

/-- Whether the condition `b` behind the phrase `q`, which introduces the letters `own`, says what a letter of this phrase is that nothing else introduces. `some true`: this letter is an
argument, `$x>0$` behind `for every function $f$ such that $f(x)>0$`, so that the condition is one of the phrase. `some false`: the words do not say it, `$x>0$` behind `for every real number
$a$ such that $x+a>0$`. `none`: not so, or the phrase compares its letter alone, `$a>1$` behind `for every $x$ with $x>a$`. `said`: the letters of the statement. -/
def goesInside (e : Env) (own said : List Codes) (q b : Items) : Option Bool := do
  let c ← (List.range q.length).findSome? fun i => if i > 1 then after conditionLinks (q.drop i) else none
  let named := (lettersIn c).filter fun v => !own.contains v && !e.known.contains v && !said.contains v && (lettersIn b).contains v
  if named.isEmpty then none
  let fs := c.filterMap fun i => match i with | .mt ts => some ts | _ => none
  if fs.any fun ts => meet (Natural.argumentsOf own ts) named then some true
  else if fs.all (Natural.comparesAlone (e.known ++ named) own) then none else some false

/-- `goesInside` for the phrase `q` in front of a statement, `s`, and what stands behind it: `if $x>0$ we have $f(1)>0$`. -/
def frontGoesOn (e : Env) (s : Scope) (q r : Items) : Option Bool :=
  if !r.head?.any (·.isIn [w!"if", w!"when"]) then none else
  let b := (r.drop 1).takeWhile fun i => !i.isIn [[44], w!"we", w!"then"]
  goesInside e s.own (lettersIn (r.drop (b.length + 1))) q b

/-- `for all $x\in X$, …`, `for every NP we have …`: the phrase in front of a statement, and the statement. A comma goes on with the phrase only
if a new letter follows (`for all $x\in X$, $y\in Y$, …`). -/
def quantFront (cond : Env → Items → Option Got) (e : Env) (is : Items) : Option (Scope × Items) :=
  let ends := (List.range is.length).filter fun j => j > 1 && match is[j]? with
    | some i => (i.key == [44] && startsStatement (opening (is.drop (j + 1)))) ||
        (i.isIn [w!"we", w!"there", w!"it", w!"one", w!"every", w!"each", w!"no", w!"if"] && startsStatement (opening (is.drop j)))
    | none => false
  -- (`inside`: the phrase has a condition with `if` of its own, `For every function $f$ such that $f(x)>0$ if $x>0$ we have $f(1)>0$.`)
  let rec go : Bool → List Nat → Option (Scope × Items) → Option (Scope × Items)
    | _, [], best => best
    | inside, j :: js, best => match quantifier cond e (is.take j), best with
      | none, _ => go inside js best
      | some s, none => if frontGoesOn e s (is.take j) (is.drop j) == some true then go true js none else
        go inside js (some ({ s with hard := s.hard || inside }, dropComma (is.drop j)))
      | some s, some (b, r) => if s.own.length > b.own.length then go inside js (some (s, dropComma (is.drop j))) else some (b, r)
  go false ends none

/-- The letters in force that the words `there is a real number $s$` introduce again. (Not a letter of the sentence itself: `For every integer $x$ there is $x\in A$ …`
binds it twice.) -/
def Env.older (e : Env) (is : Items) : List Codes :=
  if !is.head?.any (·.key == w!"there") then [] else
  let front := is.takeWhile fun i => !i.isIn [[44], w!"such", w!"with", w!"satisfying", w!"for"]
  -- (`there are at least $n$ real numbers $s$`)
  let words := match front.drop 2 with
    | i :: r => if i.key == w!"at" then r.drop 2 else if i.isIn [w!"exactly", w!"precisely"] then r.drop 1 else i :: r
    | [] => []
  ((Natural.phraseNames (front.take 2 ++ words)).map (·.1)).eraseDups.filter fun v => e.vars.contains v && !e.own.contains v

/-- `there is NP such that …`: the words up to the condition, and the condition. -/
def existFront (e : Env) (is : Items) : Option (Scope × Items) := do
  if !(starts ph!"there is" is || starts ph!"there are" is || starts ph!"there exists" is || starts ph!"there exist" is) then none
  -- (`there are $x<y$ with …`: both letters)
  let is := (allNamed e.known [] is).getD is
  -- (up to the first comma, but those between letters, `there are real numbers $a$, $b$ and $c$ with …`)
  let letter (i : Option Natural.Item) : Bool := match i with | some (.mt ts) => (Natural.headLetters ts).length == 1 && !Natural.isStatement ts | _ => false
  let between (k : Nat) : Bool := k > 0 && letter is[k - 1]? && (letter is[k + 1]? || ((is[k + 1]?).any (·.key == w!"and") && letter is[k + 2]?))
  let here := is.take (((List.range is.length).find? fun k => (is[k]?).any (·.key == [44]) && !between k).getD is.length)
  let links : List (List Codes) := [ph!"with", ph!"satisfying", ph!"for which"]
  let (a, w, r) ← (cut [ph!"such that"] here).orElse fun _ =>
    (List.range here.length).findSome? fun i =>
      match after links (here.drop i) with
      | some r =>
        -- (`there is a real number $x$ with $x>3$ satisfying $x<y$ for all $y\in A$`: the first condition is one of the object)
        let i' := here.length - r.length + 1
        if r.head?.any (·.isM) && (after links (here.drop i')).any startsStatement then none else
        if startsStatement r then some (here.take i, if (here[i]?).any (·.key == w!"for") then [] else ph!"with", r) else none
      | none => none
  -- (`such that for every element $x$ of $S$, …`: the verb stands behind the comma)
  let r' := opening (is.drop (here.length - r.length))
  if !startsStatement r' then none
  let pos := posOf r
  let c ← match e.parse (a ++ say pos ph!"such that" ++ [markItem pos]) with
    | some (.claims .none [] [cl]) => if plain cl then some cl.clause else none
    | _ => none
  let _ ← plug .absurd 8 c
  let own := e.introduced a
  if own.isEmpty then none
  some ({ kind := .exist, own, names := (namedBy a).filter (!own.contains ·), wrap := fun x => (plug x 8 c).getD .absurd, object := w == ph!"with",
          counted := has [w!"no", w!"exactly", w!"precisely", w!"least", w!"most", w!"unique", w!"infinitely", w!"finitely", w!"one", w!"only"] a,
          capped := has [w!"no", w!"exactly", w!"precisely", w!"most", w!"unique", w!"finitely", w!"only"] a,
          given := own.map fun v => { letter := v, kind := true, more := true } }, r')

/-- Whether the letter `l` stands behind `of` in a noun phrase, `every subset of $X$`. -/
def behindOf (l : Codes) : Items → Bool
  | i :: .mt ts :: r => (i.key == w!"of" && Natural.headLetters ts == [l]) || behindOf l (.mt ts :: r)
  | _ :: r => behindOf l r
  | [] => false

/-- `every NP $x$ satisfies φ`, `every NP $x$ is …`: the phrase `for every NP $x$`, what the words after it say of its object, and the letter. -/
def everyParts (e : Env) (is : Items) : Option (Items × Items × Codes) := do
  let .wd q t :: r := is | none
  if ![w!"every", w!"each"].contains q then none
  let v ← r.findIdx? (·.isIn verbWords)
  let np := r.take v
  let vp := r.drop v
  if vp.length < 2 || vp.head?.any (·.isIn pluralVerbs) then none
  if has [[44], [59], w!"that", w!"which", w!"such", w!"where", w!"whose", w!"if"] np then none
  let [l] := e.introduced np | none
  -- (`every subset of $X$ is open`: `X` is no name of the object)
  if behindOf l np then none
  let k ← Grammar.nameTok l
  some (say t.pos ph!"for every" ++ np, if vp.head?.any (·.key == w!"satisfies") && ((vp[1]?).any (·.isM) || ((vp[1]?).any (·.isIn [w!"either", w!"both"]) && (vp[2]?).any (·.isM))) then vp.drop 1 else fm t.pos [⟨k, t.pos, true⟩] :: vp, l)

/-- `every $x\in A$ is positive if and only if $2x$ is positive`: a later statement names the object of the phrase, which then stands in front of
all of them, `for every $x\in A$, $x$ is positive if and only if $2x$ is positive`. -/
def everyFront (e : Env) (is : Items) : Option Items := do
  let (front, body, l) ← everyParts e is
  let later := (is.dropWhile fun i => !i.isIn verbWords) |>.drop 1 |>.dropWhile fun i => !i.isIn (enders.filter (· != [44]))
  -- (in `for all $y>x$` the letter is that of the phrase)
  if !(freeIn (e.with [l]) later).contains l then none
  let states : Bool := match body with | .mt ts :: _ => isStatement ts | _ => false
  some (front ++ say (posOf is) (if states then ph!"we have" else ph!",") ++ body)

/-! ### Conditions in front -/

/-- `If H, then T`, `Whenever H, T`, `Unless H, T`: whether it is `unless`, the condition, and the statement. `inner`: also where a condition stands inside of the condition. -/
def condFront (is : Items) (inner : Bool := false) : R (Option (Bool × Items × Items)) :=
  match firstOf (ph!"unless" :: conditionWords) is with
  | none => .ok none
  | some (w, r) =>
    let neg := w == ph!"unless"
    -- (`if A and if B, then C`: both)
    let rec again : Items → Items
      | i :: j :: rest => if i.isIn [w!"and", w!"or"] && j.key == w!"if" then i :: again rest else i :: again (j :: rest)
      | is => is
    match r.findIdx? (·.key == w!"then") with
    | some i =>
      let h := again (dropCommaEnd (r.take i))
      -- (`if whenever $x>a$ we have $f(x)>0$, then …`: a condition in front of the condition)
      let h' := if h.head?.any (·.isIn [w!"when", w!"whenever"]) && !neg then h.drop 1 else h
      if !inner && has [w!"if", w!"when", w!"whenever", w!"unless"] h' then unread else .ok (some (neg, h, dropComma (r.drop (i + 1))))
    | none =>
      -- (at a comma, or at `we have`)
      let comma (i : Nat) : Bool := (r[i]?).any (·.key == [44])
      let ends := (List.range r.length).filter fun i => startsClause (opening (r.take i)) &&
        (comma i && startsStatement (opening (r.drop (i + 1))) ||
          i > 0 && (r[i]?).any (·.key == w!"we") && !comma (i - 1) && startsStatement (opening (r.drop i)))
      let words (i : Nat) : Bool := (r[i + 1]?).any (·.isIn [w!"we", w!"there", w!"the", w!"it", w!"one"])
      match (match ends with | [i] => some i | _ => ends.find? words) with
      | some i => .ok (some (neg, r.take i, if comma i then r.drop (i + 1) else r.drop i))
      | none => unread

/-! ### Statements without parts -/

/-- A statement in other words: the steps of `Leanify/Natural.lean` that make one statement of it. -/
def wordings (e : Env) (is : Items) : List Items :=
  (Natural.steps { avoid := e.known } (flat is ++ [period (posOf is)])).filterMap fun v => match v with
    | [ts] => some (items (sentenceBody ts))
    | _ => none

/-- The statements that the steps make of one statement, where they are several: what it says is all of them. -/
def several (e : Env) (is : Items) : List (List Items) :=
  (Natural.steps { avoid := e.known } (flat is ++ [period (posOf is)])).filterMap fun v =>
    if v.length < 2 || v.length > 4 then none else some (v.map fun ts => items (sentenceBody ts))

/-- A statement as the grammar reads it, as a sentence of its own, or as one in other words. -/
def atom (e : Env) (is : Items) : R Got :=
  if e.skeleton then .ok { clause := .fact (.num (posOf is)), names := freeIn e is } else
  let is := dropCommaEnd is
  -- (`every $x\in S$ with $x>1$ satisfies $x^2>1$`)
  let is := match everyStep { avoid := e.known } [] is with | [[x]] => x | _ => is
  -- (`$f$ is identically zero on $D$`: `on` belongs to no adjective here)
  let is := match identicallyStep { avoid := e.known } [] is with | [[x]] => x | _ => is
  if is.isEmpty || has [w!"if", w!"iff", w!"whenever", w!"when", w!"unless", w!"provided", w!"implies", w!"imply", w!"then", w!"otherwise",
      w!"whereas", [59]] is then unread else
  let got (x : Items) : Option Got := match e.parse x with
    | some (.claims .none binds cs) =>
      if cs.isEmpty || !cs.all plain || !binds.all quantifies then none else
      let c := match cs with | [c] => c.clause | cs => .both (cs.map (·.clause))
      some { clause := binds.foldr Clause.under c, names := freeIn e is }
    | _ => none
  match got is with
  | some g => .ok g
  | none =>
    -- (`a continuous function is bounded`: of every one or of some)
    if is.head?.any (·.isIn [w!"a", w!"an"]) then unread else
    let vs := (wordings e is).take 12
    match ((vs.findSome? got).orElse fun _ => ((vs.take 4).flatMap fun v => (wordings e v).take 6).findSome? got).orElse fun _ =>
        -- (`$a+b$ and $ab$ are even`: a statement about each)
        ((several e is).take 4).findSome? fun v => (v.mapM got).map fun gs => { clause := .both (gs.map (·.clause)), names := (gs.flatMap (·.names)).eraseDups } with
    | some g => .ok g
    | none => unread

/-- The clauses that `and` joins. What a noun before a formula says of it (`the integer $x$ is positive`) is no clause of its own. -/
def conjuncts : Nat → Clause → List Clause
  | 0, c => [c]
  | f + 1, c => match c with
    | .both cs => if cs.any (·.isNoun) then [c] else cs.flatMap (conjuncts f)
    | c => [c]

def joinAll (o : Op) (gs : List Got) : Got :=
  let cs := gs.map (·.clause)
  { clause := match o, cs with
      | _, [c] => c
      | .or, c :: rest => (c :: rest).dropLast.foldr Clause.orC ((c :: rest).getLast?.getD c)
      | _, cs => .both (cs.flatMap (conjuncts 4))
    names := (gs.flatMap (·.names)).eraseDups, hard := gs.any (·.hard) }

/-- The statements of a list after `if and only if`, `A, B, and C`: the last one joined to the others, as the grammar groups them. -/
def joinList (o : Op) (gs : List Got) : Got :=
  let all := joinAll o gs
  match o, gs.reverse with
  | .and, l :: m :: k :: rest => { all with clause := .both [(joinAll o (m :: k :: rest).reverse).clause, l.clause] }
  | _, _ => all

def link (o : Op) (a b : Got) : Got :=
  { clause := match o with
      | .iff => .iffC a.clause b.clause
      | .cond => .ifClause b.clause a.clause
      | .unless => .ifClause (.noneExist b.clause) a.clause
      | _ => .ifClause a.clause b.clause
    names := (a.names ++ b.names).eraseDups, hard := a.hard || b.hard }

/-! ### The groups -/

/-- The statements of a clause of places (`Env.skeleton`). -/
def placesIn : Nat → Clause → List Nat
  | 0, _ => []
  | f + 1, c => match c with
    | .fact (.num n) => [n]
    | .both cs => cs.flatMap (placesIn f)
    | .orC p q | .iffC p q | .ifClause p q => placesIn f p ++ placesIn f q
    | .noneExist c | .under _ c | .thereIs _ c | .ifThen _ c | .aliased _ c | .existsNP _ _ (some c) | .infinitelyMany _ (some c)
    | .countSuch _ _ _ (some c) => placesIn f c
    | .existsNPs _ cs => cs.flatMap (placesIn f)
    | _ => []

/-- Whether a clause of places holds where the statements at the places `ts` hold, with its quantifiers left out. -/
def holdsAt (ts : List Nat) : Nat → Clause → Bool
  | 0, _ => true
  | f + 1, c => match c with
    | .fact (.num n) => ts.contains n
    | .both cs | .existsNPs _ cs => cs.all (holdsAt ts f)
    | .orC p q => holdsAt ts f p || holdsAt ts f q
    | .iffC p q => holdsAt ts f p == holdsAt ts f q
    | .ifClause p q => !holdsAt ts f p || holdsAt ts f q
    | .noneExist c => !holdsAt ts f c
    | .under _ c | .thereIs _ c | .ifThen _ c | .aliased _ c | .existsNP _ _ (some c) | .infinitelyMany _ (some c)
    | .countSuch _ _ _ (some c) => holdsAt ts f c
    | _ => true

/-- What the quantifiers and the conditions with new letters of a clause of places are about: the statements under each of them. -/
def scopesIn : Nat → Clause → List (Nat × List Nat)
  | 0, _ => []
  | f + 1, c => match c with
    | .both cs => cs.flatMap (scopesIn f)
    | .orC p q | .iffC p q => scopesIn f p ++ scopesIn f q
    | .ifClause p q => (if (placesIn f p).isEmpty then [(0, placesIn f q)] else []) ++ scopesIn f p ++ scopesIn f q
    | .noneExist c => scopesIn f c
    | .under _ c => (1, placesIn f c) :: scopesIn f c
    | .thereIs _ c | .existsNP _ _ (some c) | .infinitelyMany _ (some c) | .countSuch _ _ _ (some c) | .aliased _ c => (2, placesIn f c) :: scopesIn f c
    | .existsNPs _ cs => (2, cs.flatMap (placesIn f)) :: cs.flatMap (scopesIn f)
    | .ifThen _ c => (0, placesIn f c) :: scopesIn f c
    | _ => []

/-- Whether two groupings of the same statements say the same: for all truth values of the statements, with every quantifier over the same ones. -/
def sameGrouping (a b : Clause) : Bool :=
  let xs := (placesIn 40 a).eraseDups
  let ys := (placesIn 40 b).eraseDups
  let ss := scopesIn 40 a
  let ts := scopesIn 40 b
  let within (x : Nat × List Nat) (y : Nat × List Nat) : Bool := x.1 == y.1 && x.2.all y.2.contains && y.2.all x.2.contains
  let subsets : List (List Nat) := xs.foldr (fun x acc => acc ++ acc.map (x :: ·)) [[]]
  xs.length ≤ 8 && xs.all ys.contains && ys.all xs.contains && ss.length == ts.length && ss.all (fun s => ts.any (within s)) &&
    ts.all (fun t => ss.any (within t)) && subsets.all fun hs => holdsAt hs 40 a == holdsAt hs 40 b

def unclearDisplay : Codes :=
  w!"the display puts statements together that the words of the sentence group in another way: put the condition first (If $C$, then $A$ if and only if $B$), or write two sentences"

def unclearMix : Codes :=
  w!"`and` and `or` without a comma between them can be grouped in two ways: put a comma where the outer one joins ($A$, or $B$ and $C$; either $A$ or $B$, and $C$), or write `both` before the two that belong together ($A$ or both $B$ and $C$)"
/-- `A, B and C, or D`. -/
def unclearInner : Codes :=
  w!"a list beside another word can be grouped in more than one way: in `$A$, $B$ and $C$, or $D$`, the list `$A$, $B$ and $C$` is one part, or `$A$`, `$B$ and $C$` and `$D$` are three. " ++
    w!"Write the word of the list in the place of its commas if it is one part ($A$ and $B$ and $C$, or $D$), and the outer word if it is not ($A$, or $B$ and $C$, or $D$)"
/-- `A or B, C or D`. -/
def unclearComma : Codes :=
  w!"a comma without a word between two statements with `or` ($A$ or $B$, $C$ or $D$) says neither that both hold nor that one of them does: write `and` or `or` behind it ($A$ or $B$, and $C$ or $D$)"
def unclearSuch : Codes :=
  w!"the condition with `or` behind the noun is not read here: introduce the object in a sentence of its own (Let $x$ be a real number such that …)"
def unclearOr : Codes :=
  w!"all of the condition behind `is the …` says which object it is, and its alternatives are not read there: write it as one formula ($x$ is the integer with $x=1\\lor x>5$), or say in a sentence of its own what the object is"
def unclearElse : Codes :=
  w!"what stands after `, or` may go on with the condition before it, or be an alternative of the whole statement: drop the comma ($A$ if $B$ or $C$), or put the alternative first ($C$, or $A$ if $B$)"
def unclearBehind : Codes :=
  w!"what stands behind a condition between commas may go on with the condition, or be a statement of its own: put the condition first (If $B$ and $C$, then $A$), or drop the comma before it ($A$ if $B$, and $C$)"
/-- `If there is an integer $k$ such that $n=2k$ if and only if $n>3$, then …`. -/
def unclearExistence : Codes :=
  w!"the equivalence may be a part of what `there is` says of the object, or have the whole existence as one side: write an assumption of its own, with the existence at its end (Suppose that $C$ if and only if there is …)"

/-- `For every $x\in A$, $x>0$, $f(x)>0$ and $g(x)>0$.` -/
def unclearApposed : Codes :=
  w!"the formula between commas behind the range may be a condition on its letter or the first of several statements: write `with` for a condition (For every $x\\in A$ with $x\\ne0$, we have $B$ and $C$), and `we have` in front of the statements (For every $x\\in A$ we have $x\\ne0$, $B$ and $C$)"

/-- `$A$ or $B$, with $C$`. -/
def unclearWithOr : Codes :=
  w!"what stands behind `, with` may be about the last alternative alone or about both: write `both … and` in the alternative ($A$, or both $B$ and $C$), or `and` behind it (either $A$ or $B$, and $C$)"

/-- `There is a real number $x$ with $x^2=a$ if and only if $a\ge0$, for every real number $a$.` -/
def unclearRangeOver : Codes :=
  w!"the range at the end may be about the whole sentence or about the object of `there is` alone: put it in front (For every $a$, there is $x$ with $A$ if and only if $B$), or behind `such that` (There is $x$ such that for every $a$ we have $A$ if and only if $B$)"

/-- `$x^2=1$ if and only if $x=\pm1$, and $x^2>1$ for all $x>1$`. -/
def unclearRangeBeside : Codes :=
  w!"the range or the condition at the end may be about the last statement alone or about the equivalence or implication in front of it too: write two sentences ($A$ if and only if $B$. For all $x>1$ we have $C$.), or put the range in front of both statements (For all $x>1$ we have $C$, and $A$ if and only if $B$)"

/-- `There are exactly two integers $k$ with $A$ or $B$`, where `B` does not name `k`. -/
def unclearCounted : Codes :=
  w!"the statement behind `or` does not name the objects that are counted: it may be a part of their condition or an alternative of the whole statement. Put a comma before `or` for an alternative (There are exactly two integers $k$ with $A$, or $B$), or name the object in it for a condition"

/-- `there is no $x\in A$ with $x>1$, so $x\le1$`, `there is exactly one real number $x$ with $x^3=8$, and $x=2$`, about the object `x`. -/
def unclearCapped (x : Codes) : Codes :=
  w!"the statement behind the comma names $" ++ x ++ w!"$, which stands for the objects that are counted (`no`, `exactly one`, `at most two`): as one more condition on them it would change the statement " ++
    w!"about their number. Leave out the comma for a condition (there is exactly one $x$ with $A$ and $B$), or write a sentence of its own with a letter of its own (If $y$ is a real number with $A$, then $B$)"

/-- `$f(x)\ge0$ whenever $x\ge0$ or $f(x)\le-1$ for some $x<0$`, `$f(x)<f(y)$ whenever $x<y$ or $f(x)>f(y)$ whenever $x<y$`. -/
def unclearAlternative : Codes :=
  w!"the words do not say what the statement after `or` belongs to: it may go on with the condition before it, or be an alternative of the whole statement. Put a comma before `or` for an alternative " ++
    w!"($A$ if $B$, or $C$ for some $y$), or put the condition in front (If $B$ or $C$ for some $y$, then $A$)"

/-- The finding about `x` of `there is no $x$ with $f(x)=0$, and $f(x)<f(y)$ whenever $x<y$`. -/
def unclearObject (x : Codes) (two : Bool := true) : Codes :=
  w!"the range or the condition at the end names $" ++ x ++ w!"$, which stands for an object of the statement before it: the words do not say whether it is about this $" ++ x ++
    w!"$ or introduces another one. " ++ (if two then w!"Write two sentences, or give" else w!"Give") ++ w!" the second statement letters of its own ($f(s)<f(t)$ whenever $s<t$)"

/-- `A or B only if C`, `A or B if and only if C`. -/
def unclearOrLink : Codes :=
  w!"the link at the end may be about the last statement alone or about the whole alternative: write `either` if it is about both (either $A$ or $B$ only if $C$, either $A$ or $B$ if and only if $C$), or write two sentences"
def unclearEnd : Codes :=
  w!"the link at the end may be about the last statement alone or about the whole alternative: write `either` if it is about all of it (either $A$ or $B$ if and only if $C$)"
def unclearMany : Codes :=
  w!"several links of statements can be grouped in more than one way: put the last condition first (If $D$, then …), or write two sentences"
def unclearList : Codes :=
  w!"what stands after a list of statements may be about the last one alone or about all of them: put it first (If $D$, then $A$, $B$, and $C$), or put a comma before it"
def unclearPhrase : Codes :=
  w!"the statement after `and` names no letter of the phrase with `for every` before it: the phrase may be about it or not. Put this statement first ($B$ and for every $x\\in X$ we have $A$), or put the phrase after its statement ($A$ for every $x\\in X$ and $B$)"

def unclearLinks : Codes :=
  w!"what stands after `and` may go on with the condition before it or be a statement of its own: put a comma before `and` ($A$ if $B$, and $C$ if and only if $D$), or write two sentences"

/-- The finding about `C` of `$A$ if $B$, and $C$`, where `B` introduces the letter `x` and `C` compares it. -/
def unclearCondition (x : Codes) : Codes :=
  w!"the formula behind the condition names $" ++ x ++ w!"$, which only this condition introduces, so that it can be one more condition on $" ++ x ++
  w!"$ or a second statement: write one condition (if $x>0$ and $x\\ne1$), or put the condition in front of both statements (If $x>0$, then …)"

def unclearLinksOfList : Codes :=
  w!"the list behind the condition may be a part of it, or further statements beside the first one: put the condition in front (If $B$, $C$ and $D$, then $A$), or give the further statements a sentence of their own"

def unclearInside : Codes :=
  w!"the condition behind `such that` introduces a letter that the phrase names before it, so that it can be a part of the phrase or a condition of the whole statement: write `whenever` in a phrase in front (For every function $f$ such that $f(x)>0$ whenever $x>0$, we have …), or say in the phrase what the letter is (for every real number $a$ such that $x+a>0$ for all $x>0$)"

def unclearImplies : Codes :=
  w!"`implies` beside another link of statements can be grouped in two ways: write the implication with `if` (If $A$, then $B$ if and only if $C$), or put it in a sentence of its own"

def unclearChain : Codes :=
  w!"a chain of equivalences may say that all the statements are equivalent, or that the first one is equivalent to the equivalence of the others: write that they are equivalent (The following are equivalent: …), or join two equivalences with `and`"

def unclearBoth : Codes :=
  w!"the implication may be about the last statement alone or about both: write it with `if` (If $A$ and $B$, then $C$), or give it a sentence of its own"

def unclearReach : Codes := Natural.reachText

def unclearWhole : Codes :=
  w!"the condition at the end names a letter of the phrase before it, and behind a comma it may be about the whole statement: drop the comma, or put the condition first ($A$ if and only if for all $x$, if $C$, then $B$)"

def unclearWith : Codes :=
  w!"what stands at the end introduces a letter that the statement before `, with` names too: the words do not say whether it is about this statement as well. If it is, put it in front (For all $x>1$, we have $A$ and $B$); if not, introduce the letter before (For every real number $x$ we have $A$, with $B$ for $x>1$)"

def unclearWithBehind : Codes :=
  w!"the statement behind `, with` may stand under the condition before the comma or not: put this condition first (If $C$, then $A$, with $B$ if $D$), or write two sentences"

def unclearWithRange : Codes :=
  w!"the words do not say which range or condition the statement before `, with` has, and which one the statement behind it: put what holds for both in front (For $0<v<1$ we have $A$, with $B$ for $v\\ge\\frac12$), or write two sentences"

def unclearBut : Codes :=
  w!"what stands after `but` may go on with the condition or with the statement before it: write `and` in the condition ($A$ if $B$ and $C$), or put a comma before `but`"

/-- `that` opens a statement of the sentence, as in `Suppose that A and that B`, if the `that` before it does: not in `if A, then we have that
B and that C`. -/
def thats : Bool → List Run → List Run
  | _, [] => []
  | inside, r :: rest => { r with that := r.that && !inside } :: thats (inside || r.thatIn) rest

/-- The statements between the places where `cuts` holds, each block with its first statement. -/
def blocks (cuts : Run → Bool) : List Run → List (List Run)
  | [] => []
  | r :: rest => match blocks cuts rest with
    | [] => [[r]]
    | b :: bs => if b.head?.any cuts then [r] :: b :: bs else (r :: b) :: bs

/-- The letters of the range behind a statement, `x` of `$f(x)>1$ for all $x\in A$`. (With a letter in force the range is still a part of the words.) -/
def Run.ranged (r : Run) : List Codes :=
  (r.tail.map (·.own)).getD [] ++ Natural.phraseLetters (((r.body.drop 1).dropWhile (!·.isIn [w!"for"])).drop 1)

/-- A list whose last word stands without a comma, beside a statement that the other word `o` joins: `A, B and C, or D`, `A, B or C, and D`. The words do not say
whether `A`, `B` and `C` are one part of it, or `A` a part of its own. (Not in `A and B, C, or D`, `A and B, C and D, or E` and `A, or B and C, or D`.) The list may
begin behind a link: `E if A, B or C, and D`. -/
def listInside (o : Op) (bs : List (List Run)) : Bool :=
  (bs.zip (bs.drop 1)).any fun (a, b) => (a.length == 1 || a.getLast?.any (·.op.isLink)) && b.head?.any (·.op == .list) && !(b.drop 1).any (·.op.isLink) &&
    (b.drop 1).any fun r => (r.op == .and || r.op == .or) && r.op != o

/-- `$y>0$ with $x\ne y$` behind `$A$ for all $x>0$ and`: the range goes on, with a condition on its letters. -/
def Run.rangeOn (p s : Run) : Bool :=
  let every : List Codes := [w!"all", w!"every", w!"each", w!"any"]
  let ranged : Bool := match p.body.reverse with
    | .mt φ :: w :: r => Natural.isRange φ && (w.isIn [w!"for"] || (w.isIn every && r.head?.any (·.isIn [w!"for"])))
    | _ => false
  let q := if s.body.head?.any (·.isIn every) then s.body.drop 1 else s.body
  ranged && s.op == .and && !s.comma && s.fronts.isEmpty && match q with
    | .mt ψ :: w :: _ => Natural.isRange ψ && w.isIn [w!"with", w!"such", w!"satisfying"]
    | _ => false

/-- A letter in force that one statement introduces again, while a statement beside it names the letter too. The range behind a statement: `$f(x)>0$ if
$f(x)>1$ for all $x\in A$` after `Let $x$ be a real number.` or `For every real number $x$,`. Its subject, for the statements behind it: `every $x\in A$
is positive if $f(x)>1$`. The words do not say whether the other `x` is the new one. A comma parts two statements, other than one before `or`, one before a condition of what
stands before it (`…, provided that $f(x)>1$`), and those of a list `$A$, $B$, and $C$` (`across`: also statements that a comma parts). With whether it is the range. -/
def takenAgain (e : Env) (rs : List Run) (across : Bool := false) : Option (Codes × Bool) :=
  let listed (r : Run) (i : Nat) : Bool := !r.that && !r.thatIn && (r.op == .list ||
    (r.op == .and && i > 0 && (rs[i - 1]?).any fun s => s.op == .list || has [[44]] s.body))
  let rs := rs.zipIdx.map fun (r, i) => if listed r i then { r with comma := false } else r
  let parted (r : Run) : Bool := r.comma && r.op != .or && r.op != .cond && r.op != .unless && !across
  let led (r : Run) : List Codes := r.fronts.flatMap (·.own)
  let first := (rs.head?.map led).getD []
  (blocks parted rs).findSome? fun b => b.zipIdx.findSome? fun (r, i) =>
    let before := (e.ofResult ++ e.own ++ first ++ (b.take i).flatMap led).eraseDups
    let subject := (Natural.phraseLetters r.body).filter (!r.ranged.contains ·)
    before.findSome? fun v =>
      let named (s : Run) : Bool := !s.ranged.contains v && !(Natural.phraseLetters s.body).contains v &&
        ((match s.done with | some g => g.names | none => freeIn e s.body).contains v || s.fronts.any (·.names.contains v))
      let beside (after : Bool) : Bool := b.zipIdx.any fun (s, j) => (if after then i < j else i != j) && named s && !(j > 0 && (led s).contains v) && !(j == i + 1 && r.rangeOn s)
      if r.ranged.contains v && beside false then some (v, true) else if subject.contains v && beside true then some (v, false) else none

/-- A letter of the running text (`vs`) that the range behind a statement introduces again, while another statement or a condition, which no phrase in front binds, names it
too: `$a>0$, and $a^3>0$ for every $a>0$` after `Let $a>1$.` With a comma, too, the words do not say whether that is the `a` of the text. So it is where the subject of a
statement introduces the letter, and a later one names it: `every real number $a$ is positive, and $a>0$`. With whether it is the range. Not where the range introduces another letter of the
other statement, and so is about both: `$|x-y|<\delta$ implies $|f(x)-f(y)|<\varepsilon$ for all real numbers $x$ and $y$` after `Let $x$ be a real number.` -/
def textTakenAgain (e : Env) (vs : List Codes) (rs : List Run) : Option (Codes × Bool) :=
  let led (r : Run) : List Codes := r.fronts.flatMap (·.own)
  let first := (rs.head?.map led).getD []
  let named (v : Codes) (s : Run) : Bool := !(led s).contains v &&
    (s.fronts.any (·.names.contains v) || (!s.ranged.contains v && !(Natural.phraseLetters s.body).contains v &&
      (match s.done with | some g => g.names | none => freeIn e s.body).contains v))
  let again (ls : List Codes) : List Codes := ls.filter fun v => vs.contains v && !first.contains v
  let shared (r s : Run) : Bool := r.ranged.any fun w => !vs.contains w && named w s
  (rs.findSome? fun r => ((again r.ranged).find? fun v => rs.any fun s => named v s && !shared r s).map (·, true)).orElse fun _ => rs.zipIdx.findSome? fun (r, i) =>
    ((again (Natural.phraseLetters r.body)).find? fun v => !r.ranged.contains v && (rs.drop (i + 1)).any (named v)).map (·, false)

def unclearAgain : Codes × Bool → Codes
  | (v, true) => w!"the range at the end introduces $" ++ v ++ w!"$ again, and a statement beside it names the $" ++ v ++
      w!"$ from before: the words do not say whether the range is about both statements. Put the range in front (For all $" ++ v ++
      w!"$ …, we have …), or give it another letter"
  | (v, false) => w!"the subject of a statement introduces $" ++ v ++ w!"$ again, and a statement beside it names $" ++ v ++
      w!"$: the words do not say whether this is the new one or the one from before. Put the phrase in front (For every $" ++ v ++
      w!"$ …, we have …), or give it another letter"

def unclearOlder (v : Codes) : Codes :=
  w!"the words `there is` introduce $" ++ v ++ w!"$ again, and a later statement of the sentence names $" ++ v ++
    w!"$: the words do not say whether this is the new one or the one from before. Give the new one another letter"

/-- The letters in force that a phrase in front of a statement introduces again: `$s$` of `for every real number $s$ we have …` after `Let $s>2$.` They are new in all that
stands under the phrase. A bound alone, `for every $s>1$`, does not say what the letter is: it is such a phrase only at the start of a claim. -/
def Env.olderFront (e : Env) (start : Bool) (is : Items) : List Codes :=
  let q := is.takeWhile fun i => !i.isIn [[44], w!"we", w!"there", w!"it", w!"one", w!"if"]
  let vs := ((Natural.phraseNames q).map (·.1)).eraseDups.filter fun v => e.vars.contains v && !e.own.contains v
  vs.filter fun v => start || (givenBy q [v]).any (·.kind)

/-- How many of the statements `rs` behind `such that $A$` stand under `such that` too: those up to a comma, a list, and what names the object (`own`), with a condition
of its own. `object`: what stands behind `with` or `satisfying`. `at'`: 0 before the first comma, 1 in a list, 2 after a comma and `and`, 3 after a list, 4 behind
`$A$, $B$ and $C$`, a list to which `, and $D$` adds nothing. -/
def behindSuch (own : List Run → Bool) (object : Bool) : List Run → Nat :=
  -- (`with $x>0$ and $B$ is not empty`: a clause in words that does not name the object is no object of `with`)
  let words (s : Run) : Bool := s.done.isNone && (s.op == .and || s.op == .or) && (!s.fronts.isEmpty || s.body.length > 1)
  let rec go : Nat → Nat → List Run → Nat
    | n, _, [] => n
    | n, at', s :: ss =>
      if object && at' == 0 && !s.comma && words s && !own [s] then n else
      -- (`such that $A$ implies $B$`: the implication is what holds of the object, also where `B` does not name it)
      if s.op == .implies || s.op == .imply then go (n + 1) at' ss
      else if s.op.isLink then (if own (s :: ss) then n + 1 + ss.length else if at' == 2 && !s.comma then go (n + 1) 2 ss else n)
      else if !s.comma then go (n + 1) (if at' == 1 && s.op == .and then 4 else at') ss
      else if s.op == .list then
        -- (`such that $s\ge0$, $x\ge-s$ and $x\le s$ for all $x\in A$`: the end of the list stands under the range)
        (if s.lastOp == some .and then go (n + 1) 4 ss
         else if ((s :: ss).dropWhile fun u => u.op == .list).head?.any (fun u => u.op == .and || u.op == .or) then go (n + 1) 1 ss
         else if s.lastOp.isSome then go (n + 1) 3 ss
         else if (((s :: ss).takeWhile fun u => u.op == .list).getLast?).any (·.lastOp.isSome) then go (n + 1) 1 ss else n)
      else if at' == 1 || (at' == 4 && s.op == .or) then go (n + 1) 3 ss
      else if own [s] then go (n + 1) 2 ss else n
  go 0 0

/-- A letter in force that `there is` introduces again, while a statement names it that the words alone do not put under `such that`: `There is a real number $s$ such that
$s\ge0$, and $s\ge1$.` after `Let $s>2$.` In a list, `such that $s\ge0$, $s\ge1$, and $s\le3$`, all statements are about the new one. Behind `with` that is so for formulas that `and`
or `or` joins, and not for `there is $s\in A$ with $s>1$ implies $s>0$`, `… but $s<3$`, `… and $s$ is positive`. -/
def olderNamed (e : Env) : List Run → Option Codes
  | [] => none
  | r :: rest =>
    let object := (r.fronts.getLast?).any (·.object)
    let near := behindSuch (fun _ => false) object rest
    let near := if object then min near ((rest.findIdx? fun s => (s.op.isLink && !s.comma) || s.op == .but).getD near) else near
    let far := rest.drop near
    -- (up to a phrase that introduces it once more)
    let next (v : Codes) : List Run := far.takeWhile fun s => !s.fronts.any (·.own.contains v)
    ((r.fronts.flatMap (·.older)).find? fun v => (next v).any fun s => (s.names e ++ (s.tail.map (·.names)).getD []).contains v).orElse fun _ => olderNamed e rest

/-- The ranges behind a comma among the words `h`, `$f(x)>0$, for all $x>1$`: what stands in front of the comma, and the range. -/
def commaRanges (h : Items) : List (Items × Items) :=
  (List.range h.length).filterMap fun k =>
    if (h[k]?).any (·.key == [44]) && (h[k + 1]?).any (·.key == w!"for") && (h[k + 2]?).any (·.isIn [w!"all", w!"every", w!"each", w!"any"]) then
      some (h.take k, (h.drop (k + 1)).takeWhile (·.key != [44]))
    else none

/-- What is in force without the letters `vs`. -/
def Env.without (e : Env) (vs : List Codes) : Env :=
  if vs.isEmpty then e else
  let cut (ls : List Codes) : List Codes := ls.filter (!vs.contains ·)
  let others (gs : List Given) : List Given := gs.filter (!vs.contains ·.letter)
  { e with known := cut e.known, vars := cut e.vars, ofResult := cut e.ofResult, own := cut e.own, led := others e.led, earlier := others e.earlier }

/-- The letters that the words `q` of a phrase introduce again, where a phrase in front of an earlier statement of the sentence has introduced them.
`for every $x\in B$`, `for all integers $n>1$` and `there is $x\in B$` say what the letter is: it is another one. A bound alone, `for $x>1$`,
introduces the letter again where the phrase before gave a bound alone too (`For $x>2$ we have $P$, and for $x>1$ we have $Q$`), and is one more
condition where that phrase says what the letter is and no more (`For every prime $p$ we have $P$, and for $p>2$ we have $Q$`). Behind `For every integer
$n>2$ …` the words `for every $n>1$` do not say again that `n` is an integer: a finding. So it is with an interval, `for $n\in[1,5]$`. A bound alone behind the later statement
(`behind`), `For $x>0$ we have $P$, and $Q$ for $x<1$`, does not say whether the first one still holds, unless the two exclude each other or the second one lies in the first one. -/
def Env.renewed (e : Env) (exist : Bool) (q : Items) (behind : Bool := false) : R (List Codes) :=
  let old := e.earlier.map (·.letter)
  -- (not `$u$` and `$w$` of `for every path $P$ from $u$ to $w$`)
  let formulas := Natural.objectFormulas (q.takeWhile fun i => !i.isIn [w!"such", w!"with", w!"satisfying", w!"where", w!"which"])
  -- (`for all integers $m<n$`: both letters)
  let plural := (q[1]?).any (·.key == w!"all")
  let heads := formulas.flatMap fun ts =>
    let ls := Natural.introduces { avoid := [] } ts
    if plural && ls.all old.contains then ls else Natural.headLetters ts
  let vs := (heads.filter old.contains).eraseDups
  if vs.isEmpty || exist then .ok vs else
  let now := givenBy q vs
  let before := e.earlier.filter fun g => vs.contains g.letter
  let range := Natural.rangeOf q
  let apart : Bool := before.any fun g => (Natural.rangeOf g.words).apart range
  let within : Bool := before.all fun g => (Natural.rangeOf g.words).within [g.letter] range
  let lost : Bool := before.any fun g => g.counts && Natural.inInterval g.letter q && now.any fun n => n.letter == g.letter && !n.counts
  if !e.lenient && (lost || (behind && now.all (!·.kind) && before.all (!·.kind) && !apart && !within)) then unclear Natural.reachText
  else if now.all (·.kind) || before.all (!·.kind) then .ok vs
  else if now.all (!·.kind) && before.all (fun g => g.kind && !g.more) then .ok (if apart then vs else [])
  else if e.lenient then .ok vs else
  -- (`there is no $x\in\mathbb{R}$ with $f(x)=0$, and $f(x)\le1$ for all $x<0$`: the letter of an object)
  unclear (match vs.find? e.objects.contains with | some v => unclearObject v | none => Natural.reachText)

/-- The letters that the phrase in front of the statement `is` introduces again (`Env.renewed`). -/
def Env.anew (cond : Env → Items → Option Got) (e : Env) (is : Items) : R (List Codes) :=
  if e.earlier.isEmpty then .ok [] else
  let e' := e.without (e.earlier.map (·.letter))
  if is.head?.any (·.key == w!"for") then
    match quantFront cond e' is with
    | some (_, t) => e.renewed false (dropCommaEnd (is.take (is.length - t.length)))
    | none => .ok []
  else if is.head?.any (·.key == w!"there") then
    match existFront e' is with
    | some _ => e.renewed true (is.takeWhile (·.key != [44]))
    | none => .ok []
  else .ok []

/-- The letters that the range `is` behind a statement introduces again. -/
def Env.anewBehind (cond : Env → Items → Option Got) (e : Env) (is : Items) : R (List Codes) :=
  if e.earlier.isEmpty then .ok [] else
  match rangeAt cond (e.without (e.earlier.map (·.letter))) is with
  | .ok (some (s, _)) => e.renewed false s.words (behind := true)
  | _ => .ok []

/-- The rest `, $B$, …, and $C$` of a list of formulas `$A$, $B$, …, and $C$`. Not `, and $B$` alone. -/
def restOfList (is : Items) : Items :=
  let formula (i : Item) : Bool := match i with | .mt ts => isStatement ts | _ => false
  let rec commas : Items → Bool
    | [] => true
    | [c] => c.key == [44]
    | c :: a :: r => c.key == [44] && formula a && commas r
  match is.findIdx? (·.isIn [w!"and", w!"or"]) with
  | some j => if j ≥ 2 && commas (is.take j) && (is[j + 1]?).any formula && !(is[j + 2]?).any (·.isIn [w!"and", w!"or", w!"but"]) then is.take (j + 2) else []
  | none => []

/-- `there is $x\in A$ such that $P$ or $Q$`, `every $x\in A$ satisfies $P$ and $Q$` where another `x` is in force: the words `such that` and
`satisfies` say that both statements are about the new one. The words of this statement, and what is in force without the older `x`. -/
def newAgain (e : Env) (is : Items) : Option (Items × Env) := do
  let k ← is.findIdx? (·.isM)
  let stops : List Codes := [[44], [59], w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"assuming", w!"only", w!"precisely", w!"exactly", w!"then"]
  let here := is.take k ++ (is.drop k).takeWhile (!·.isIn stops)
  -- (`… and hence $Q$`: a statement of its own)
  let here := match (List.range here.length).find? fun i => (here[i]?).any (·.key == w!"and") && (after drawnWords (here.drop (i + 1))).isSome with
    | some i => here.take i
    -- (`every $x\in A$ satisfies $x>0$, $x>1$, and $x>2$`)
    | none => if (here.getLast?).any (·.isM) then here ++ restOfList (is.drop here.length) else here
  let behind := is.drop here.length
  let front := is.take k ++ (here.drop k).takeWhile fun i => !i.isIn ([w!"such", w!"with", w!"satisfying", w!"for"] ++ Natural.verbWords)
  let vs := (Natural.phraseLetters front).filter e.vars.contains
  -- (not a letter of the sentence itself: `For every integer $x$ there is $x\in A$ …` binds it twice)
  if vs.isEmpty || vs.any e.own.contains then none
  let joined (r : Items) : Bool := has [w!"and", w!"or", w!"but", w!"implies"] r
  let formulas (r : Items) : Bool := (r.takeWhile (·.key != w!"for")).all fun i => match i with
    | .mt ts => isStatement ts
    | _ => i.isIn [w!"and", w!"or", w!"either", w!"both", [44]]
  let e' := e.without vs
  let first := (is.head?.map (·.key)).getD []
  let ok : Bool :=
    if first == w!"there" then
      -- (`there is $x$ such that $A$ and $B$ if $C$`: the condition may be one of `B`)
      (behind.isEmpty || behind.head?.any (·.isIn [[44], w!"and"])) && joined (here.drop front.length) &&
        match cut [ph!"such that", ph!"for which"] here with
        | some (_, _, r) => startsStatement r
        | none => match cut [ph!"satisfying", ph!"with"] here with
          | some (_, _, r) => formulas r
          | none => false
    else if first == w!"every" || first == w!"each" then
      joined (here.drop front.length) && match everyParts e' here with
        | some (_, b, l) => vs.contains l && (formulas b || !joined b)
        | none => false
    else if first == w!"no" || first == w!"some" then
      let r := here.drop front.length
      r.head?.any (·.isIn verbWords) && (!joined r || (r.head?.any (·.isIn [w!"satisfies", w!"satisfy"]) && formulas (r.drop 1)))
    else if first == w!"all" || first == w!"any" then
      -- (a list alone: `all $x\in A$ satisfy $x>0$, $x>1$, and $x>2$`)
      let r := here.drop front.length
      has [[44]] r && r.head?.any (·.isIn [w!"satisfies", w!"satisfy"]) && formulas (r.drop 1)
    else false
  if ok then some (here, e') else none

/-- The condition of a sentence that starts with `if`, where a further `if` or `when` stands in it: `if $A$ if and only if $B$, then $C$`. -/
def linkedCondition (is : Items) : Option Items := do
  let (_, r) ← firstOf (ph!"unless" :: conditionWords) is
  let i ← r.findIdx? (·.key == w!"then")
  let h := dropCommaEnd (r.take i)
  if has [w!"if", w!"when", w!"whenever", w!"unless"] h then some h else none

/-- The findings about the grouping of statements around a link. -/
def linkFindings : List Codes := [unclearIff, unclearOnly, unclearBoth, unclearOrLink]

/-- Whether a statement behind `, with` follows a condition, `$A$ if $C$, with $B$ if $D$`. `inside`: what stands before `rs` is a part of a condition. -/
def withBehind : Bool → List Run → Bool
  | _, [] => false
  | inside, r :: rest => (r.goesOn && r.comma && inside) || withBehind (if r.op.isLink then r.op != .iff else inside && !r.comma) rest

/-- Whether a statement behind `, with` follows a condition, a side of an equivalence or an alternative: `$A$ if $B$, with $C$ for $D$`, where `C` goes on
with the condition or with all of it. A comma before another statement ends them. -/
def withBehindLink : Bool → List Run → Bool
  | _, [] => false
  | linked, r :: rest => (linked && r.going) || withBehindLink (r.op.isLink || r.op == .or || (linked && (!r.comma || r.going))) rest

/-- Whether a range behind `, with` is about a letter that the condition in front introduces: `If $0<v<1$, then $A$, with $B$ for $v\ge\frac12$`, `… for all
$v\ge\frac12$`. -/
def withBehindIf (rs : List Run) : Bool :=
  let new := rs.flatMap fun r => (r.fronts.filter (·.byIf)).flatMap (·.own)
  rs.any fun r => match r.tail with
    | some t => r.going && meet (t.own ++ t.conds.flatMap (·.letters)) new
    | none => r.done.isNone && Natural.endsInWith r.body && meet ((Natural.sayings (Natural.ownTail r.body)).map (·.1)) new

/-- The finding about `B` of `A, with B`, where `B` is a condition on a letter that the sentence introduces before. -/
def unclearLetter (x : Codes) : Codes :=
  w!"what stands behind `, with` is a condition on $" ++ x ++ w!"$, and the sentence introduces $" ++ x ++
  w!"$ before it: say it in the phrase that introduces the letter (for all $x>0$ with $x<3$; if $n=2k$ for some integer $k$)"

/-- The letter among `new` that the words `b` behind `A, with` put into a set, or of which alone they say something in formulas: `x` of `$f(x)>0$ for $x>0$,
with $x<3$` and of `… with $x\in A$`. `about`: the letters of `A`; a claim about `x` alone may go on with one more, `every $x\in A$ satisfies $x\ge0$, with
$x\ne1$`. -/
def conditionBehind (new about : List Codes) (b : Items) : Option Codes :=
  let b := b.takeWhile (!·.isIn [[44]])
  let fs := b.filterMap fun i => match i with | .mt ts => some ts | _ => none
  if fs.isEmpty || !b.all (fun i => i.isM || i.isIn [w!"and", w!"or"]) then none else
  let inSet (ts : List PTok) : Bool := placed ts && !(Natural.headLetters ts).isEmpty && (Natural.headLetters ts).all new.contains
  let ls := lettersIn b
  if fs.any inSet || (!ls.isEmpty && ls.all new.contains && (about.isEmpty || !about.all new.contains)) then ls.find? new.contains else none

/-- `conditionBehind` for the letters of a phrase or a condition in front: `For $x>0$ we have $f(x)>0$, with $x<3$`. -/
def withOnLetter : List Codes → Items → List Run → Option Codes
  | _, _, [] => none
  | new, before, r :: rest =>
    let new := if r.fronts.isEmpty then new else (r.fronts.filter fun s => s.kind == .all || s.kind == .cond).flatMap (·.own)
    let here : Option Codes := if r.done.isSome || r.tail.isSome || rest.head?.any (·.op.isLink) then none else
      if r.going then conditionBehind new (lettersIn before) r.body else match cutLast [ph!", with"] r.body with
      | some (a, _, b) => conditionBehind new (lettersIn a) b
      | none => none
    here.orElse fun _ => withOnLetter new r.body rest

/-- The statements with `but` as `and`. `A if B but C`: a part of the condition, or a further statement. -/
def settle (e : Env) (rs : List Run) : R (List Run) :=
  if !e.lenient && (withBehindLink false rs || withBehindIf rs) then unclear unclearWithRange else
  if let some x := (if e.lenient then none else withOnLetter [] [] rs) then unclear (unclearLetter x) else
  let rec go : Bool → List Run → R (List Run)
    | _, [] => .ok []
    | cond, r :: rest =>
      if r.op == .but && cond && !e.lenient then unclear unclearBut else
      let cond := if r.op.isLink then [Op.cond, .unless, .only].contains r.op else cond && !r.comma
      match go cond rest with
      | .ok rs => .ok ((if r.op == .but then { r with op := .and } else r) :: rs)
      | .error e => .error e
  if !e.lenient && withBehind false rs then unclear unclearWithBehind else
  match if e.lenient then none else (takenAgain e rs).map unclearAgain <|> (olderNamed e rs).map unclearOlder with
  | some msg => unclear msg
  | none => go false (thats false rs)

/-- The letters that a statement is about: those in front of its `is` or `are`. -/
def aboutOf (is : Items) : List Codes := lettersIn (is.takeWhile fun i => !i.isIn [w!"is", w!"are", w!"be"])

/-- The nouns of a condition that are about a letter in force (`vars`) which is not among its new ones: `integers $x$` of `$x$ and $y$ are integers` about
a known `x`. And the binders of the others. `about`: the letters that the condition is about, `$x$` and not `$X$` in `points $x$ of $X$`. -/
def heldBy (about new vars : List Codes) (bs : List Bind) : List (Codes × List Chunk) × List Bind :=
  let isName (c : Chunk) : Bool := match c with | .m [.id x] => about.contains x | _ => false
  let old (b : Bind) : Option (Codes × List Chunk) := match b with
    | .noun np => (match np.find? isName with
      | some (.m [.id x]) => if vars.contains x && !new.contains x then some (x, np.takeWhile (!isName ·) ++ (np.dropWhile (!isName ·)).drop 1) else none
      | _ => none)
    | _ => none
  let parts (b : Bind) : List Bind := match b with | .many bs => bs | b => [b]
  let held := (bs.flatMap parts).filterMap old
  if held.isEmpty then ([], bs) else
  (held, bs.filterMap fun b => match b with
    | .many bs => (match bs.filter fun b => (old b).isNone with | [] => none | [b] => some b | bs => some (.many bs))
    | b => if (old b).isNone then some b else none)

/-- How loosely a statement is joined to the one before it. -/
def Run.weight (r : Run) : Nat := if r.comma then 3 else if r.op.isLink then 2 else 1

/-- `$a>0$ and $b>0$ hold`: the last statement of a group without `hold`. -/
def holdOf (r : Run) : Option Run :=
  match r.body with
  | .mt ts :: rest => if isStatement ts && [ph!"hold", ph!"both hold", ph!"all hold", ph!"hold true", ph!"are true", ph!"are satisfied"].contains
      (rest.map (·.key)) then some { r with body := [.mt ts] } else none
  | _ => none

/-- Plain statements joined by `and` and commas, or one statement with a range: the forms of the grammar group them so too. -/
def listed (rs : List Run) : Bool :=
  let plain (r : Run) : Bool := (r.op == .and || r.op == .list) && r.fronts.isEmpty && r.group.isEmpty && r.done.isNone
  match rs with
  | [r] => plain r && !r.tail.any (·.kind == .cond)
  | _ => rs.all fun r => plain r && r.tail.isNone

/-- Whether the grouping of the statements has to be kept: they are more than a list, or a comma parts a statement from the range behind another one that
introduces its letter again, `Suppose that $f(x)>0$, and $f(x)>1$ for all $x\in A$.` about an `x` of the result (a form of the grammar puts both under
the range). -/
def grouped (e : Env) (rs : List Run) : Bool := !listed rs || (takenAgain e rs true).isSome

/-! ### Descriptions

`$e$ is the element of $G$ with $ex=x$ for all $x\in G$` says that no other element is such. The range belongs to the condition, and so does each further
condition on `e` (`with $ex=x$ and $e\in H$`): cut off from it, it would leave a condition that other objects meet too. -/

/-- What stands behind `$x$ is the integer with $x^2=4$` where it is about `x` again: `and $x>0$` is one more condition that says which integer it is
(`some (some r)`: what follows it). A list (`, $x>0$ and $x<9$`), `or $x=1$` and `and $x$ is positive` can be that or a statement of their own
(`some none`). -/
def furtherCondition (cur is : Items) : Option (Option Items) := do
  let ([.mt s], np) ← isThe cur | none
  let some [v] := Natural.singles s | none
  let states (i : Item) : Bool := match i with | .mt ts => isStatement ts && (Natural.letters ts).contains v | _ => false
  if !has [w!"with", w!"such", w!"satisfying"] np || !(cur.getLast?).any states then none
  let comma := is.head?.any (·.key == [44])
  let i :: rest := dropComma is | none
  let joined := i.isIn [w!"and", w!"or", w!"but"]
  let r := if joined then rest else i :: rest
  let stated := r.head?.any states
  if comma then (if !joined && stated then some none else none) else
  if i.key == w!"and" && stated then
    let r := r.drop 1
    -- (`… and $x>0$ if $C$`, `… and $x>0$ or $C$`: `unclearCond`, `unclearMix`)
    if r.isEmpty || r.head?.any (·.isIn [[44], [59], w!"and", w!"then"]) || iffWords.any (starts · r) ||
        (r.head?.any (·.key == w!"for") && (r[1]?).any (·.isIn rangeWords)) then some (some r) else none
  else
    let again : Bool := match r with | .mt ts :: w :: _ => Natural.singles ts == some [v] && w.isIn verbWords | _ => false
    if joined && (stated || again) then some none else none

def unclearFurther : Codes :=
  w!"what stands behind the condition of `is the …` names the object again: it may be one more condition that says which object it is, or a statement of its own. Join conditions with `and`, as formulas ($x$ is the integer with $x^2=4$ and $x>0$), or write two sentences"

/-- The letters that a formula binds as a range, `b` of `$b>1$`, `$0<b<1$` and `$b\in B$`; none of `$b^2\ge0$`. -/
def rangeLetters (ts : List PTok) : List Codes :=
  let ts := bodyOf ts
  match (Math.simplify (ts.length + 1) ts).bind Grammar.binderMath with
  | some (vs, _) => vs
  | none => []

/-- What stands behind the range of the statement `cur`, where this range binds letters in force again (`$a+b>2$ for all $a>1$` after `Let $a$ and $b$ be real numbers.`) and a formula with a
range follows, `and $b>1$` or `, $b>1$`. If the statement names its letter, it goes on with the range (`some (some r)`: what follows it), and the grammar reads both. With `or`, and behind a claim that does
not name the letter, it can be a part of the range or a statement of its own (`some none`). In an assumption, a formula about a letter that the statement does not name, or that compares two of its
letters, is a condition of its own (`$a\le b+\varepsilon$ for all $\varepsilon>0$ and $b\le a$`). -/
def furtherRange (e : Env) (cur is : Items) : Option (Option Items) := do
  let a :: .mt ts :: r := is | none
  if !a.isIn [[44], w!"and", w!"or"] || !(r.isEmpty || r.head?.any (·.isIn enders)) then none
  let i ← (List.range cur.length).reverse.find? fun i => (cur[i]?).any (·.key == w!"for") && (cur[i + 1]?).any (·.isIn [w!"all", w!"every", w!"each", w!"any"])
  let range := cur.drop (i + 2)
  let formulas := range.filterMap fun (j : Item) => match j with | .mt ts => some ts | _ => none
  let own := (formulas.flatMap rangeLetters).eraseDups
  let vs := rangeLetters ts
  if vs.isEmpty || formulas.isEmpty || formulas.any (fun ts => (rangeLetters ts).isEmpty) || !(range.getLast?).any (·.isM) || !own.all e.vars.contains || meet own vs ||
      has [w!"with", w!"such", w!"satisfying", w!"that", w!"where", w!"which", w!"or"] range then none
  let said := freeIn e (cur.take i)
  let named := vs.all said.contains
  if a.key == [44] && !named then none
  -- (`for every real number $a>1$ and $b>1$`: the words count one number)
  let single : Bool := (cur[i + 1]?).any (·.isIn [w!"every", w!"each"]) && range.any fun j => !j.isM && !j.isIn [[44], w!"and"]
  if a.key == w!"or" || (single && named) then some none else
  let others := (Natural.letters ts).filter fun v => !vs.contains v && !own.contains v
  if !named || meet others said then (if e.hyp then none else some none) else some (some r)

/-- A statement and the range behind it with `and` for its commas, where no form of the grammar reads the two together: behind a display, `\[ a+b>2 \]` (`\[ a+b>2 \] holds`) and `for all
$a>1$ and $b>1$`, and with a noun, `for all real numbers $a>1$ and $b>1$`. -/
def rangeApart (is : Items) : Option (Items × Items) := do
  let i ← (List.range is.length).reverse.find? fun i => (is[i]?).any (·.key == w!"for") && (is[i + 1]?).any (·.isIn [w!"all", w!"every", w!"each", w!"any"])
  let front := is.take i
  let range := (is.drop i).flatMap fun j => if j.key == [44] then say j.pos ph!"and" else [j]
  let display : Bool := match (if front.getLast?.any (·.key == w!"holds") then front.dropLast else front).getLast? with
    | some (.mt (t :: _)) => (match t.tok with | .begin _ => true | _ => false)
    | _ => false
  if display || (range.drop 2).any (fun j => !j.isM && !j.isIn [w!"and"]) then some (front, range) else none

/-- Whether a formula behind the range `s` of the statement `cur` may be a part of it, which the words of the range do not say: `for every real number $a>1$ and $b>1$`, `for all $a>1$ or $b>1$`
with new letters, or with letters in force that the range introduces again. -/
def besideRange (e : Env) (cur : Items) (s : Scope) (is : Items) : Bool := match is with
  | a :: .mt ts :: _ =>
    let vs := rangeLetters ts
    let said := freeIn e cur
    a.isIn [[44], w!"and", w!"or"] && s.kind == .all && !s.own.isEmpty && !vs.isEmpty && vs.all said.contains && !meet vs s.own &&
      !meet ((Natural.letters ts).filter fun v => !vs.contains v && !s.own.contains v) said &&
      (vs.all (!e.known.contains ·) || (a.key != [44] && s.own.all e.vars.contains))
  | _ => false

def unclearBeside : Codes :=
  w!"the formula behind the range may be a part of it or a statement of its own: put the range in front (For all $a>1$ and $b>1$ we have …), or put a comma before `and`. For one of two conditions write `whenever $a>1$ or $b>1$`"

def unclearDescribed : Codes :=
  w!"the range at the end may belong to the condition that says which object it is, or to the whole statement: write it directly behind this condition, with `for all` ($e$ is the element of $G$ with $ex=x$ for all $x\\in G$), or give the statement a sentence of its own"

/-- The letters of the ranges that stand behind words that name them and say which object a statement is about: `n` of `$S$ is the set of integers less
than $n$ for all $n\in A$` (`Compile.theNoun`). `true`: of a range without `all`, `for $n>2$`, which is a condition where `n` is known: not one whose letter stands
in front of `the`. -/
def rangesBehind (is : Items) : List (Codes × Bool) :=
  ((List.range is.length).flatMap fun k => match isThe (is.drop k) with
    | some ([_], np) =>
      let np := np.takeWhile (·.key != w!"then")
      (List.range np.length).flatMap fun j => match np.drop j with
        | a :: q :: r => if j == 0 || a.key != w!"for" || !(q.isM || q.isIn rangeWords) ||
              (np[j - 1]?).any (·.isIn [w!"and", w!"or", w!"but", w!"that"]) then [] else
            match (q :: r).find? (·.isM) with
            | some (.mt ts) =>
              ((headLetters ts).filter fun v => (lettersIn (np.take j)).contains v && !(q.isM && (lettersIn (is.take k)).contains v)).map (·, q.isM)
            | _ => []
        | _ => []
    | _ => []).eraseDups

/-! ### What stands in front of the first statement, and the later ones

`If $a>1$, then $a^2>a$, and for every integer $n\ge1$ we have $a^n\ge a$.`: the condition is one of every statement behind it. The same holds for a
range, `For $a>1$ we have …, and …`. It ends

* before a new `if … then …`, unless the statement follows from the ones before it (`, so if $b>a$, then …`). A range on a letter ends there only where
  the new condition is about this letter;
* before a statement whose own range or condition is about the same letter: `For every $x\in A$ we have …, and for every $x\in B$ we have …`, `If
  $a>2$, then …, and for $a<0$ we have …`. -/

/-- Whether what stands in front of a statement is about a later one: it is (`under`), it is not (`ends`), it does not matter, since the statement names
nothing of it (`free`), or the words do not say it (`unsaid`). -/
inductive Reach where
  | under | ends | free | unsaid
  deriving DecidableEq

def Scope.reach (e : Env) (s : Scope) (u : Run) : Reach :=
  -- (`For all $n\ge1$ we have $A$, and $\lim_{n\to\infty}a_n=0$`: an `n` of its own)
  let names := (u.names e).filter fun v => !s.own.contains v || u.leaves e v
  let about := s.own ++ s.conds.flatMap (·.letters)
  let t := u.fronts.head?.getD {}
  let new := t.conds
  -- (`If $a>2$, then …, and for every $a\in B$ we have …` with `a` in force: another `a`)
  let again := u.again ++ (u.fronts.flatMap (·.own)).filter fun v => s.conds.any (·.heads.contains v)
  -- (`…, so if $b>a$, then …` follows from what stands before it)
  let newIf := s.byIf && t.byIf && u.op == .and && !u.drawn
  -- (the conditions of `s` on a letter that the new ones are about)
  let old := s.conds.filter fun c => new.any fun d => meet c.letters d.heads
  let replaced (c : Cond) : Bool := new.any fun d => meet c.letters d.heads && sameSort c.sort d.sort
  let kept := (s.conds.filter fun c => !replaced c).flatMap (·.letters) ++
    ((s.conds.filter replaced).flatMap (·.letters)).filter fun v => !new.any (·.letters.contains v)
  -- (`For every $x$, $A$, if and only if $B$ for all $x\in S$`: the phrase in front is about the whole equivalence)
  if meet again about && !u.op.isLink then
    let others := s.own ++ (s.conds.filter fun c => !meet c.letters again).flatMap (·.letters)
    if meet names (others.filter (!again.contains ·)) then .unsaid else .ends
  -- (`…, and if moreover $a<3$, then …`: one more condition)
  else if t.added || meet names s.own then .under
  else if s.conds.isEmpty then
    if s.own.isEmpty && newIf then .ends
    else if !s.own.isEmpty && u.comma && u.op == .and && u.fronts.any (·.kind != .exist) then .free else .under
  else if newIf then .ends
  else if !old.isEmpty then
    -- (`If $x>1$, then …, and for $x<5$ we have …`: the second condition may be added to the first one, or take its place)
    if s.byIf && addable s.conds new then .unsaid
    else if old.all replaced && !meet (names.filter fun v => !new.any (·.heads.contains v)) kept then .ends else .unsaid
  else if t.byIf && !u.drawn && !meet names about then .free
  else .under

/-- Whether `u` is a condition behind a statement, or has a range behind it, on a letter of the condition `s` in front of an earlier one and of the same
kind: `if $a>1$, then $P$, and $Q$ if $a<0$`. It may take the place of `s` or be added to it (`Natural.unclearFront`, for the words in front of a sentence). -/
def Scope.repeatedBy (s : Scope) (u : Run) : Bool :=
  let heads := match u.body with | [.mt ts] => headsOf ts | is => lettersIn (is.takeWhile fun i => !i.isIn verbWords)
  let behind := (if (u.op == .cond || u.op == .unless) && u.fronts.isEmpty then [(heads, sortOf u.body)] else []) ++
    (u.tail.toList.flatMap (·.conds)).map fun d => (d.heads, d.sort)
  s.conds.any fun c => behind.any fun (vs, sort) => sameSort c.sort sort && meet c.heads vs

/-- How many of the statements `rest` behind its own what stands in front is about, and how many it can be about. -/
def Scope.count (e : Env) (s : Scope) (rest : List Run) : R (Nat × Nat) :=
  let ks := rest.map (s.reach e)
  let far := (ks.findIdx? (· == .ends)).getD rest.length
  let named (u : Run) : Bool := s.own.any (u.leaves e)
  -- (a statement behind the end that names another letter of the phrase, `y` of `For all $x\in A$ and $y\in B$ …, and for every $x\in C$ …`)
  let late := ((List.range rest.length).drop far).any fun j => (rest[j]?).any fun u =>
    meet ((u.names e).filter fun v => !((rest.take (j + 1)).drop far).any (·.again.contains v)) s.own
  if !e.lenient && ((ks.take far).contains .unsaid || late) then unclear unclearReach else
  let n := ((List.range far).find? fun k => ks[k]? == some .free && !((rest.take far).drop (k + 1)).any named).getD far
  .ok (n, far)

/-- Whether what stands in front cannot be about the first `n` of the later statements. -/
def Scope.endsBefore (e : Env) (rest : List Run) (n : Nat) (s : Scope) : Bool := match s.count e rest with
  | .ok (_, most) => most < n
  | .error _ => true

/-- The innermost ones of what stands in front of a statement (`fronts`, the innermost first) that are about the same later statements: how many they
are, and the number of these statements. -/
def groupOf (e : Env) (rest : List Run) (fronts : List Scope) : R (Nat × Nat) :=
  let rec go : Nat → Nat → Nat → List Scope → R (Nat × Nat)
    | k, n, _, [] => .ok (k, n)
    | k, n, far, t :: outer => do
      let (m, most) ← t.count e rest
      if most < n then unclear unclearReach
      else if m ≤ n then go (k + 1) n (min far most) outer
      -- (`If $n>3$, then for every $x\in A$ we have $P$, and for every $y\in B$ we have $Q$`: the condition is about both, the phrase about `P`)
      else if t.own.isEmpty || far < m then (if outer.any (·.endsBefore e rest n) then unclear unclearReach else return (k, n))
      else go (k + 1) m (min far most) outer
  match fronts with
  | [] => .ok (0, rest.length)
  | s :: outer => do
    let (n, far) ← s.count e rest
    go 1 n far outer

/-- `$L\ge R$ and $L=R$`: an inequality, and the same two sides equal. -/
def equalityPair (a b : Run) : Bool :=
  let bare (r : Run) : Bool := r.fronts.isEmpty && r.group.isEmpty && r.tail.isNone && r.done.isNone
  let same (x y : List PTok) : Bool := x.map (·.tok) == y.map (·.tok)
  bare a && bare b && match a.body, b.body with
    | [.mt s], [.mt t] => (match Flex.splitTop isRelTok (bodyOf s), Flex.splitTop isRelTok (bodyOf t) with
      | some (l, r, x), some (l', r', x') => (isLe r.tok || isGe r.tok) && r'.tok == .msym 61 && same l l' && same x x'
      | _, _ => false)
    | _, _ => false

/-- The letters that some of the statements introduce again. -/
def againOf (rs : List Run) : List Codes := (rs.flatMap (·.again)).eraseDups

/-- `$x$ is a real number such that $A$ and $B$, or $C$`: the words that say what the object is, and its condition, where this has alternatives. -/
def beSuch (is : Items) : Option (Items × Items) := do
  let v ← is.findIdx? (·.isIn [w!"is", w!"are"])
  if v == 0 || !(is.take v).all fun i => i.isM || i.isIn [[44], w!"and"] then none
  let i ← (List.range is.length).find? fun i => i > v + 1 && (after conditionLinks (is.drop i)).any startsStatement
  let r ← after conditionLinks (is.drop i)
  if ((is.take i).drop v).any (·.isIn [[44], [59], w!"and", w!"or", w!"but", w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"for"]) || !has [w!"or"] r then none
  some (is.take i, r)

/-- `$m$ is the only divisor of $n$ such that $m$ is even or $m>5$`: the alternatives `c` of `beSuch` say which object it is, and cut off from the words `a` they would be a
statement of their own. Not where they are about a letter of another object that `a` introduces, `the square of an integer $a$ such that $a>1$ or $a<-1$`. -/
def saysWhich (known : List Codes) (a c : Items) : Bool := (isThe a).any fun (_, np) =>
  let own : Nat := match np.findIdx? (·.isM) with
    | some i => if has [w!"of"] (np.take i) || (np[i]?).any fun x => (match x with | .mt ts => (single ts).isNone | _ => true) then 0 else i + 1
    | none => 0
  !meet ((lettersIn (np.drop own)).filter (!known.contains ·)) (lettersIn c)

/-- `Suppose that $x$ is a real number such that $x>1$ or $x<0$.` about a new letter: `Let $x$ be a real number such that $x>1$ or $x<0$.` `known`: the letters in force, about
which it is an assumption. -/
def introduced (known : List Codes) (toks : List PTok) : List PTok :=
  let body := sentenceBody toks
  let is := items body
  let head := is.takeWhile (·.isIn [w!"suppose", w!"assume", w!"we", w!"now", w!"that", w!"further", w!"furthermore", w!"also", w!"moreover", w!"next", [44]])
  if !has [w!"suppose", w!"assume"] head then toks else
  let r := is.drop head.length
  match beSuch r with
  | none => toks
  | some (a, _) =>
    let subj := a.takeWhile fun i => !i.isIn [w!"is", w!"are"]
    let np := a.drop (subj.length + 1)
    let plural : Bool := (a[subj.length]?).any (·.isIn [w!"are"])
    let ms := subj.filterMap fun i => match i with | .mt ts => some ts | _ => none
    let new (ts : List PTok) : Bool := match singles ts with | some vs => !vs.any known.contains | none => false
    if ms.isEmpty || !ms.all new || !(plural || np.head?.any (·.isIn [w!"a", w!"an"])) || np.head?.any (·.key == w!"the") then toks else
    flat (say (posOf is) ph!"let" ++ subj ++ say (posOf r) ph!"be" ++ np ++ r.drop a.length) ++ toks.drop body.length

/-- The alternatives that `or` joins. -/
def disjuncts : Nat → Clause → List Clause
  | 0, c => [c]
  | f + 1, c => match c with
    | .orC p q => disjuncts f p ++ disjuncts f q
    | c => [c]

/-- Whether the forms of the grammar, which do not look at the commas, give the statements of a condition the grouping `c` (`Env.skeleton`): each part between
two `and` is one statement, or alternatives without a comma. -/
def plainGroups (rs : List Run) (c : Clause) : Bool :=
  let or_ (n : Nat) : Bool := rs.any fun r => posOf (r.group ++ r.body) == n && r.op == .or && !r.comma
  (conjuncts 40 c).all fun c => match disjuncts 40 c with
    | .fact (.num _) :: ds => ds.all fun d => match d with | .fact (.num n) => or_ n | _ => false
    | _ => false

/-- A clause of formulas as one formula. -/
def formulaOf : Nat → Clause → Option MT
  | 0, _ => none
  | f + 1, c => match c with
    | .fact φ | .holds φ | .scoped φ [] none none => some φ
    | .both cs => (cs.mapM (formulaOf f)).bind fun ms => match ms with | m :: rest => some (rest.foldl MT.land m) | [] => none
    | .orC p q => (formulaOf f p).bind fun p => (formulaOf f q).map fun q => MT.lor p q
    | _ => none

/-- Whether the claims of a sentence, or statements inside a statement. -/
inductive Place where
  | claim | hyp | inner
  deriving DecidableEq

/-- The statement `r` as two, `$A$` and `$B$` of `$A$, with $B$`, where a range or a condition stands at the end or further statements follow: `$f(v)\ge0$,
with $f(v)=0$ for $v\ge\frac12$` says the second one of these `v` alone. A comma before the range says it of both. `next`: what joins the next statement. -/
def behindWith (e : Env) (r : Run) (next : Option (Op × Bool × Items)) : R (List Run) :=
  let ranged := r.tail.any (!·.parted)
  let joined := next.any fun (_, comma, _) => !comma
  match (if r.done.isNone then cutLast [ph!", with"] r.body else none) with
  | some (a, _, b) =>
    -- (`$a>1$ or $b>2$, with $c>3$`; not `$n=2k$ or $n=2k+1$, with $k\in\mathbb{Z}$`)
    if !e.lenient && r.op == .or && startsClause a && (match b with | [.mt ts] => isStatement ts && (Natural.letters ts).all e.known.contains | _ => false) then unclear unclearWithOr else
    if !startsClause a || !startsClause b || has [[44], [59]] b then .ok [r] else
    -- (`$n$ is even if $n=2k$, with $k\in\mathbb{Z}$`: a part of the condition)
    if !(ranged || joined || (r.op.isLink && (lettersIn b).all e.known.contains)) then .ok [r] else
    -- (`every $x\in A$ is positive, with $x>1$ if $x\ne2$`: the `x` of the phrase)
    if meet (quantified e.settled a) (lettersIn b) then
      (if !e.lenient && (ranged || next.any fun (op, comma, _) => op.isLink && !comma) then unclear unclearWithRange else .ok [r])
    else .ok [{ r with body := a, tail := none, again := [] }, { op := .and, comma := true, body := b, tail := r.tail, inside := e.inOne a b, going := true }]
  | none => .ok [r]

mutual

/-- The statements of `is`, which starts with one; `op`, `comma`: how it is joined to what is before it. -/
def runs : Nat → Env → Op → Bool → Items → R (List Run)
  | 0, _, _, _, _ => unread
  | f + 1, e, op, comma, is => do
    let cond (e : Env) (is : Items) : Option Got := match (do eval f e .inner (← settle e (← runs f e.inside .and false is)) : R Got) with | .ok g => some g | .error _ => none
    let that := thatAhead is
    let is := opening (opening is)
    -- (`…, and for every $a>1$ we have …` behind `If $a>2$, then …` with `a` in force: a condition on it, as `for $a>1$`)
    let is := match is with
      | i :: w :: .mt ts :: rest =>
        let ls := Natural.headLetters ts
        if i.key == w!"for" && w.isIn [w!"every", w!"all", w!"each", w!"any"] && isStatement ts && !placed ts && !ls.isEmpty && ls.all e.heldEarlier.contains
          then i :: .mt ts :: rest else is
      | _ => is
    -- (`…, and for every $x\in B$ we have …` behind `For every $x\in A$ we have …`: another `x`)
    let vs ← e.anew cond is
    -- (`there is a real number $s$ such that …` where another `s` is in force)
    let older := e.older is ++ vs.filter e.olds.contains
    let start := e.start
    let e := { e.without vs with start := false }
    let front (s : Scope) (rs : List Run) : List Run := match rs with
      | r :: rest => { r with fronts := s :: r.fronts, again := vs ++ r.again, that, thatIn := r.that || r.thatIn } :: rest
      | [] => []
    -- (`if $f(x)>1$ for all $x\in A$ if and only if $f(x)>0$, then …` is left to the forms of the grammar, but not where a letter is introduced again)
    let inner : Bool ← match linkedCondition is with
      | none => pure false
      | some h => match runs f e.inside .and false h with
      | .ok rs => do
        if let some x := takenAgain e rs then
          if !e.lenient then unclear (unclearAgain x)
        -- (`If there is no $x\in A$ with $f(x)>1$ whenever $f(x)>0$, then …` where another `x` is in force)
        if let some v := olderNamed e rs then
          if !e.lenient then unclear (unclearOlder v)
        -- (`If $a>1$ and $b>2$ if and only if $c>3$, then …`)
        if !e.lenient then
          match (do eval f { e.inside with skeleton := true } .inner (← settle e rs) : R Got) with
          | .error (.unclear msg) => if linkFindings.contains msg then unclear msg
          -- (`If there is an integer $k$ such that $n=2k$ if and only if $n>3$, then …`: the forms put the equivalence under `such that`)
          | _ => if (rs.head?.map (·.fronts)).any (·.any (·.kind == .exist)) && (rs.drop 1).any (·.op == .iff) then unclear unclearExistence
        -- (`If $f(x)>0$ whenever $x>0$ and $f(0)=0$, then …`: the forms take the second statement for a part of the inner condition)
        pure (rs.any fun r => r.tail.any (·.apart))
      | .error (.unclear msg) => if (msg == unclearLinks || msg == unclearLinksOfList) && !e.lenient then unclear msg else pure false
      | .error .unread => pure false
    if let some (neg, h, t) ← condFront is inner then
      let s ← hypo f e (Natural.withoutAsWell h)
      -- (`If $f(x)>0$, for all $x>1$, then $f(2)>0$.`: the forms take the range for one of the claim)
      let s := if has [w!"then"] is && (commaRanges h).any (fun (a, q) => meet (Natural.phraseLetters q) (lettersIn a)) then { s with hard := true } else s
      -- (`whenever $n>3$, …` with `n` in force: a condition on it, as after the statement; the grammar would bind `n` again)
      let s := if s.own.isEmpty && is.head?.any (·.isIn [w!"whenever", w!"when"]) && (bound [] h).any e.vars.contains then { s with hard := true } else s
      if neg && !s.own.isEmpty then unread
      let s : Scope := if neg then { s with wrap := fun c => match s.wrap c with | .ifClause h c => .ifClause (.noneExist h) c | c => c } else s
      let rest ← runs f (e.under s) op comma t
      -- (`If there is a real number $s$ such that $s>3$, then $s>1$` where another `s` is in force)
      let older := (List.range h.length).flatMap fun i => e.older (h.drop i)
      if let some v := (if e.lenient then none else older.find? fun v => rest.any fun r => (r.names e ++ (r.tail.map (·.names)).getD []).contains v) then unclear (unclearOlder v)
      return front { s with byIf := true, added := Natural.addsCondition h } rest
    let every := everyFront e is
    let is := every.getD is
    if is.head?.any (·.key == w!"for") then
      -- (`For every real number $s$ we have …` where another `s` is in force: this one is new)
      let e := e.without (e.olderFront start is)
      let some (s, t) := quantFront cond e is | unread
      if !e.lenient && frontGoesOn e s (is.take (is.length - t.length)) t == some false then unclear unclearInside
      -- (`For every $x\in A$, $f(x)>0$, we have $g(x)>0$.`: `Natural.rangeConditions` reads a condition on the letter alone)
      let said : Bool := match t with | .mt ts :: c :: w :: _ => isStatement ts && c.key == [44] && w.isIn [w!"we", w!"it", w!"one", w!"there"] | _ => false
      if !e.lenient && every.isNone && s.kind == .all && said then unclear unclearApposed
      let rest ← runs f (e.under s) op comma t
      -- (`For every $x\in A$, $x>0$, $f(x)>0$ and $g(x)>0$.`)
      let bare (r : Run) : Bool := match r.body with | [.mt ts] => r.done.isNone && r.fronts.isEmpty && r.tail.isNone && Natural.bareOn s.own ts | _ => false
      -- (not `For every $x\in A$, $x<a$, $x=a$ or $x>a$ if $b>0$.`)
      let members := rest.take 1 ++ (rest.drop 1).takeWhile fun r => r.op == .list || r.op == .and || r.op == .or
      -- (`For every $x\in A$, $x\ne0$, and for every $y\in B$ we have $f(x,y)>0$.`)
      let onward : Bool := (rest[1]?).any fun r => r.op == .and && r.comma && r.fronts.any (·.kind == .all) && meet (r.names e) s.own
      if !e.lenient && every.isNone && s.kind == .all && t.head?.any (·.isM) && rest.head?.any bare && (onward || ((rest[1]?).any (·.op == .list) && !members.all bare)) then
        unclear unclearApposed
      -- (`For all $x\in A$, $x>1$, $f(x)>0$ and $g(x)>0$ hold.`)
      let listed (r : Run) : Bool := r.fronts.isEmpty && match r.body with
        -- (not the formula of `we have $n=2k$, where $k$ is an integer`)
        | .mt ts :: c :: more => c.key == [44] && !more.head?.any (·.isIn [w!"where", w!"with"]) && Natural.bareOn s.own ts &&
            more.any fun i => match i with | .mt us => !Natural.bareOn s.own us | _ => false
        | _ => false
      if !e.lenient && every.isNone && s.kind == .all && t.head?.any (·.isM) && rest.head?.any listed then unclear unclearApposed
      -- (`every integer $x\ge5$ satisfies … if $x$ and $y$ are even integers`: what the condition says of `x` is no introduction)
      let held := every.isSome && rest.any fun r => r.tail.any fun u => u.kind == .cond && !u.own.isEmpty && meet u.names s.own
      return front { s with subject := every.isSome, hard := s.hard || held } rest
    let e' := e.without older
    if let some (s, t) := existFront e' is then
      let rest ← runs f { e'.under s with objects := s.own ++ e.objects, olds := older ++ e.olds } op comma t
      -- (`there is an $x>1$ with $f(x)>0$ implies that $f(0)>1$`: the existence implies it, or `$f(x)>0$` of one such `$x$`. Behind `such that` it is the second)
      -- (behind a comma, `, which implies that $f(0)>1$`, `, and this implies that $f(0)>1$`, the whole statement implies it)
      if s.object && !e.lenient && (rest.zip (rest.drop 1)).any fun (r, u) => (u.op == .implies || u.op == .imply) && !u.comma && !r.body.getLast?.any (·.isIn [w!"which", w!"this"]) then unclear unclearImplies
      if let some (x, op) := (if e.lenient then none else (rest.drop 1).findSome? fun u => (namedAgain e s u).map (·, u.op)) then
        unclear (unclearObject x (op == .and) ++ (if op.isLink then [] else w!", or leave out the comma in front of the statement if it is about this $" ++ x ++ w!"$"))
      return front { s with older } rest
    if is.head?.any (·.isIn [w!"both", w!"either"]) && startsClause (is.drop 1) then
      match ← runs f e op comma (is.drop 1) with
      | r :: rest =>
        -- (`either there is no $x$ with $A$ or $B$`, where `B` does not name the object: `either` joins the existence and `B`)
        let objects := r.fronts.flatMap (·.own)
        let named (s : Run) : List Codes := (s.names e).filter fun v => !s.tail.any (·.own.contains v)
        if is.head?.any (·.key == w!"either") && r.group.isEmpty && !r.fronts.isEmpty && r.fronts.all (·.kind == .exist) then
          let first := rest.takeWhile fun s => s.op == .and && !s.comma
          let more := rest.drop first.length
          if more.head?.any fun s => s.op == .or && !meet (named s) objects then
            let g ← eval f e .inner ({ r with op := .and, comma := false } :: first)
            return { op, comma, group := is.take 1, that, done := some { g with hard := true } } :: more
        -- (`both $a$ and $b$ are positive`: words of the statement)
        let w := if is.head?.any (·.key == w!"both") then w!"and" else w!"or"
        return (if has [w] r.body || !r.group.isEmpty || !r.fronts.isEmpty then { r with body := is.take 1 ++ r.body } else { r with group := is.take 1 }) :: rest
      | [] => unread
    let again : Option (Run × Option (Op × Bool × Items)) ← match newAgain e is with
      | none => pure none
      | some (here, e') => match (do eval f e' .inner (← settle e' (← runs f { e'.inside with hyp := e.hyp } .and false here)) : R Got) with
        -- (a list behind `satisfies` is one statement, also where it is not read here)
        | .error .unread => if has [[44]] here then unread else pure none
        | .error (.unclear msg) => unclear msg
        | .ok g =>
          let r : Run := { op, comma, body := here, that, done := some { g with hard := true } }
          let behind := is.drop here.length
          if behind.isEmpty then pure (some (r, none)) else match connective e true here behind with
            | some x => pure (some (r, some x))
            | none => unread
    let (r, next) ← match again with
      | some x => pure x
      | none => do
        let (body, tail, next) ← scan f e [] is
        pure (({ op, comma, body, tail, that, again := match tail with
          | some t => if Natural.endsInWith body then [] else t.own.filter fun v => e.earlier.any (·.letter == v) || e.heldEarlier.contains v
          -- (`If $x\in A$, then $P$, and $Q$ for every $x\in B$` with `x` in force: the range stands in the words of the statement)
          | none => let q := Natural.ownTail body
            if Natural.overAll q then ((Natural.sayings q).map (·.1)).filter e.heldEarlier.contains else [] } : Run), next)
    -- (`no real number $x$ satisfies $f(x)=0$, and $f(x)<f(y)$ whenever $x<y$`: the forms put the second statement under `no`)
    if let some (a, _, b) := (if !e.lenient && r.done.isNone && r.body.head?.any (·.isIn [w!"no", w!"some"]) then cut [ph!", and"] r.body else none) then
      if let some x := namedAgain e { counted := true, own := quantified e.settled a } { r with comma := true, op := .and, body := b } then unclear (unclearObject x)
    let mine ← behindWith e r next
    match next with
    | none => return mine
    | some (op', comma', rest) =>
      let before := is.take (is.length - rest.length)
      -- (`$f(v)\ge0$ for $0<v<1$, with $f(v)=0$ if and only if $v\ge\frac12$`: the range is one of both statements. `…, with $f(v)=0$ for $v\ge\frac12$`: is it?)
      if (before.getLast?).any (·.key == w!"with") && r.tail.isSome then
        let s := r.tail.getD {}
        let ls := s.own ++ s.conds.flatMap (·.letters)
        let both ← runs f { e.under s with earlier := [], heldEarlier := [] } .and true rest
        let b := both.head?.getD default
        let behind := both.drop 1
        let named := meet (b.names e) ls
        let own := b.tail.any (fun t => meet (t.own ++ t.conds.flatMap (·.letters)) ls) ||
          behind.head?.any fun u => (u.op == .cond || u.op == .unless) && meet (u.names e) ls
        -- (`$n$ is even if $n=2k$, with $k\in\mathbb{Z}$`, `$f(x)>0$ for $x>0$, with $x<3$`)
        if !e.lenient && b.tail.isNone && !behind.head?.any (·.op.isLink) then
          if let some x := conditionBehind s.own [] b.body then unclear (unclearLetter x)
        if own || (named && (s.own.isEmpty || mine.length > 1 || behind.any (·.comma))) then
          if !e.lenient then unclear unclearWithRange
        if named then return { r with tail := none, fronts := [{ s with hard := true }] } :: { b with going := true } :: behind
        return mine ++ (← runs f { e with earlier := e.led, heldEarlier := e.held } .and true rest)
      let before := if (before.getLast?).any (·.key == [44]) then before.dropLast else before
      let drawn := (before.getLast?).any (·.isIn [w!"hence", w!"thus", w!"therefore", w!"consequently", w!"so"]) || starts ph!"so that" (before.drop (before.length - 2))
      let inside := e.inOne before rest
      -- (`…, with $f(v)=0$ for $v\ge\frac12$ and $f(v)=1$ for $v\le\frac13$`: the words behind `, with` go on with the statement before them)
      let goesOn := (before.getLast?).any (·.key == w!"with") || (e.goesOn && !comma')
      let going := goesOn || (Natural.endsInWith r.body && op' == .and && !comma')
      match ← runs f { e with earlier := if going then [] else e.led, heldEarlier := if going then [] else e.held, goesOn } op' comma' rest with
      | s :: rs => return mine ++ { s with drawn, inside, goesOn, told := (announced rest).1, stated := (announced rest).2 } :: rs
      | [] => return mine

/-- Where a statement of its own begins behind the condition of the statement `cur`, whose words are `h`: the place of the word `and` before it. `$f(x)\le f(y)$ whenever $x\le y$ and
that $f(0)=0$`, `$f(x)=x\sin\frac1x$ if $x\ne0$ and $f(0)=0$`: it names none of the letters that the condition introduces. Behind `that` it is a statement of its own, and also without it
where an assumption or a definition says it of the function of the first one. `behind`: what follows `h`. -/
def apartFrom : Nat → Env → Items → Items → Items → R (Option Nat)
  | 0, _, _, _, _ => .ok none
  | f + 1, e, cur, h, behind =>
    let aside (i : Nat) : Option (R Nat) :=
      if i == 0 || !(h[i]?).any (·.key == w!"and") then none else
      -- (`if $|f(x)|\le y$ for every $y>0$ and every $x\in\mathbb{R}$`: one more range)
      -- (`… for every $y>0$ and every $z>0$`, `… and all $z>0$ with $z<y$`: its formula alone could be a statement)
      let range : Bool := match h.drop (i + 2) with
        | .mt _ :: r => r.isEmpty || (r.head?.any (·.isIn [w!"with", w!"such", w!"satisfying"]) && !r.any (·.isIn verbWords))
        | _ => false
      if (h[i + 1]?).any (·.isIn [w!"every", w!"all", w!"each", w!"any", w!"some", w!"for"]) && (range || !startsClause (h.drop (i + 1))) then none else
      match runs f e.inside .and false (h.take i), runs f e.inside .and false (h.drop (i + 1)) with
      | .ok bs, .ok cs =>
        let own := newIn e bs
        let named := cs.flatMap fun r => r.names e ++ (r.tail.map (·.names)).getD []
        let that : Bool := cs.head?.any (·.that) && !bs.any fun r => r.that || r.thatIn
        -- (`$f(x)=0$ if $x<0$ and that $f(x)=1$ if $x\ge0$`: with a condition of its own; without `that`, see `scan`)
        let more : Bool := (after (ph!"unless" :: conditionWords) behind).isSome
        -- (`$ab\ne0$ if $a\ne0$ and $b\ne0$ for all real numbers $a$ and $b$`: the range is about the letters of the condition, see `scan`)
        let ranged := cs.flatMap fun r => (r.tail.map (·.own)).getD []
        if own.isEmpty || (!that && !more && !cs.isEmpty && cs.all (·.noSubject)) || (!that && (more || !(newIn e cs).isEmpty || h.head?.any (·.key == w!"both") || ranged.any fun v => (lettersIn cur).contains v && !own.contains v)) then none else
        if that && more then some (.ok i) else
        let named := named.filter fun v => !cs.any fun r => r.tail.any (·.own.contains v)
        if meet own named then (if that then some (unclear unclearLinks) else none) else
        if that then some (.ok i) else (e.beside cur own named).map fun b => if b then .ok i else unclear unclearLinks
      | _, _ => none
    match (List.range h.length).findSome? aside with
    | some r => do return some (← r)
    | none => .ok none

/-- The list `more` behind the condition `h` of the statement `cur`, where `h` introduces letters. `, $x\ne1$ and $x\ne2$` of `$x^2>0$ if $x>0$, $x\ne1$ and $x\ne2$` goes on with the
condition, as it does with `x` in force: `some (j, true)`, its `j` words. `, $f(0)=0$ and $f(-1)=2$` of `Suppose that $f(x)>0$ if $x>0$, $f(0)=0$ and $f(-1)=2$.` are statements of their
own: `some (j, false)`. -/
def listBehind : Nat → Env → Items → Items → Items → R (Option (Nat × Bool))
  | 0, _, _, _, _ => .ok none
  | f + 1, e, cur, h, more =>
    let listed (j : Nat) : Option (R (Nat × Bool)) :=
      if j < 4 || !(j == more.length || (more[j]?).any (·.isIn [[44], [59]])) then none else
      match runs f e.inside .and false (h ++ more.take j) with
      | .ok (b :: c :: cs) =>
        let plain (r : Run) : Bool := r.fronts.isEmpty && r.tail.isNone && r.done.isNone && r.group.isEmpty && !(r.drawn || r.stated || r.told || r.that || r.thatIn)
        let own := newIn e [b]
        if own.isEmpty || b.body.length != h.length || !(b :: c :: cs).all plain || !((c :: cs).dropLast.all (·.op == .list)) ||
            !(cs.getLast?).any (fun r => r.op == .and || r.op == .or) then none else
        -- (`none`: a part of the condition, about its letters or about others in force, `if $x>0$, $a<0$ and $b<0$`)
        let said (r : Run) : Option Bool :=
          let new := (r.names e).filter (!e.known.contains ·)
          if r.noSubject then none else
          if meet own new || meet new (lettersIn cur) then none else if !new.isEmpty then some false else e.beside cur own (r.names e)
        let l := (c :: cs).map said
        if l.all (·.isNone) then some (.ok (j, true)) else
        if l.all (· == some true) && !(cs.getLast?).any (·.op == .or) then some (.ok (j, false)) else some (unclear unclearLinksOfList)
      | _ => none
    if !more.head?.any (·.key == [44]) then .ok none else
    match (List.range (more.length + 1)).findSome? listed with
    | some r => do return some (← r)
    | none => .ok none

/-- The statement that starts with `cur` and goes on with the pieces after it, its range, and the word that joins the next one. -/
def scan : Nat → Env → Items → Items → R (Items × Option Scope × Option (Op × Bool × Items))
  | 0, _, _, _ => unread
  | _ + 1, _, cur, [] => return (cur, none, none)
  | f + 1, e, cur, i :: rest => do
    let is := i :: rest
    let cond (e : Env) (is : Items) : Option Got := match (do eval f e .inner (← settle e (← runs f e.inside .and false is)) : R Got) with | .ok g => some g | .error _ => none
    -- (`exactly one of $A$ and $B$ holds, or $C$`: the verb ends the list)
    if let some (_, r) := (if cur.isEmpty then Natural.countedList is else none) then
      return ← (if r.isEmpty then .ok (is, none, none) else scan f e (is.take (is.length - r.length)) r)
    let counted : Bool := (Natural.countedList cur).any (·.2.isEmpty)
    if !e.lenient && i.isIn [w!"and", w!"or"] && Natural.heldMixture (cur ++ is) then unclear unclearMix
    if !i.isIn enders || !(counted || startsClause cur) then scan f e (cur ++ [i]) rest else
    let next (r : Items) : R (Option (Op × Bool × Items)) :=
      if r.isEmpty then .ok none else match connective e true cur r with
        | some x => .ok (some x)
        -- (`$f(v)\ge0$ for $0<v<1$, with $f(v)=0$ if and only if $v\ge\frac12$`)
        | none => match after [ph!", with"] r with
          | some x => if startsClause x then .ok (some (.and, true, x)) else unread
          | none => unread
    match furtherCondition cur is with
    | some (some r) => return ← scan f e (cur ++ is.take (is.length - r.length)) r
    | some none => if !e.lenient then unclear unclearFurther
    | none => pure ()
    match furtherRange e cur is with
    | some (some r) =>
      let all := cur ++ is.take (is.length - r.length)
      -- (they introduce their letters again)
      if !((furtherRange e all r).join).isSome then
        if let some (a, q) := rangeApart all then
          if let .ok (some (s, [])) := rangeAt cond (e.without (lettersIn q)) q then
            if s.kind == .all && !s.own.isEmpty then return (a, some s, ← next r)
      return ← scan f e all r
    | some none => if !e.lenient then unclear unclearBeside
    | none => pure ()
    let anew ← if Natural.endsInWith cur then pure [] else e.anewBehind cond (dropComma is)
    if let some (s, r) ← rangeAt cond (e.without anew) (dropComma is) then
      -- (`$f(1)>0$ for every function $f$ such that $f(x)>0$ whenever $x>0$`: a condition of the range)
      let (s, r) ← match (if e.lenient then none else after conditionWords r) with
        | none => pure (s, r)
        | some h => do
          let q := (dropComma is).take ((dropComma is).length - r.length)
          let b := h.takeWhile (!·.isIn [[44], [59]])
          let b ← match ← listBehind f (e.with s.own).inside q b (h.drop b.length) with
            | some (j, true) => pure (b ++ (h.drop b.length).take j)
            | _ => pure b
          match goesInside e s.own (lettersIn cur) q b with
          | none => pure (s, r)
          -- (`$f(x)=0$ for some real number $x$ such that $f(x)\le f(y)$ whenever $y>0$`: one `x` for all `y`, or one for each, `Natural.steps`)
          | some false => if s.kind == .some then pure (s, r) else unclear unclearInside
          | some true =>
            let q := q ++ r.take (r.length - h.length) ++ b
            match quantifier cond (e.without anew) q with
            | some t => pure ({ t with words := q, hard := true }, h.drop b.length)
            | none => unclear unclearInside
      -- (`$e$ is the element of $G$ with $ex=x$ for all $x\in G$`: a part of the condition, `Grammar.everyNPAfter`)
      if describes s.own cur then return (cur ++ withAll s.words, none, ← next r)
      if !e.lenient && besideRange e cur s r then unclear unclearBeside
      return (cur, some { s with parted := is.head?.any (·.key == [44]) }, ← next r)
    match connective e counted cur is with
    | some (.cond, comma, r) =>
      -- (`$f(x)>0$ whenever $x\in S$`: a condition that introduces letters is a range of them)
      let h := r.takeWhile fun i => !i.isIn [[44], [59], w!"if", w!"iff", w!"whenever", w!"when", w!"unless", w!"provided", w!"then", w!"only",
        w!"precisely", w!"exactly"]
      if !e.lenient then checkAny h
      if !e.lenient then checkDrawn h
      -- (`$f(x)\le f(y)$ whenever $x\le y$ and that $f(0)=0$`: the second statement is one of its own; `$x^2>0$ if $x>0$, $x\ne1$ and $x\ne2$`: the list goes on with the
      -- condition)
      let ends ← if e.lenient then pure none else apartFrom f e cur h (r.drop h.length)
      let more ← if e.lenient || ends.isSome then pure none else listBehind f e cur h (r.drop h.length)
      let onward : Items := match more with | some (j, true) => (r.drop h.length).take j | _ => []
      let h := match ends with | some i => h.take i | none => h ++ onward
      let rs ← settle e (← runs f e.inside .and false h)
      let new := newIn e rs
      -- (`$f(x)=1$ whenever $x\ge0$ and $f(x)=0$ for all $x<0$`, `… and $f(y)=0$ for all $y<0$`: the last statement with its range may stand beside the first one, or be a
      -- part of the condition)
      if let [b, c] := rs then
        let own := newIn e [b]
        -- (not `$f(0)=0$ if $f(x)\ge0$ and $f(-x)\le0$ for all $x>0$`: only the range says what the `x` of the condition is)
        let beside (t : Scope) : Bool := meet t.own (b.names e) && (meet t.own (lettersIn cur) || match b.body with | [.mt ts] => Natural.bareOn t.own ts | _ => false)
        -- (not `$f$ is increasing if $x\le y$ implies $f(x)\le f(y)$ for all $x,y$`, `$ab=0$ if $a=0$ or $b=0$ for all $a$ and $b$`, `… if both $a>0$ and $b>0$ …`: only `and` can
        -- lead out of the condition. Nor `$ab\ne0$ if $a\ne0$ and $b\ne0$ for all real numbers $a$ and $b$`: only the range says what the `b` of the first statement is)
        let whole (t : Scope) : Bool := t.own.any fun v => (lettersIn cur).contains v && !(b.names e).contains v
        if !e.lenient && !c.comma && c.op == .and && b.group.isEmpty && c.tail.any (fun t => t.kind == .all && !whole t && (beside t || (!own.isEmpty && !meet own (c.names e)))) then
          unclear unclearLinks
      -- (`$f(x)\ge0$ whenever $x\ge0$ or $f(x)\le-1$ for some $x<0$`, `… or $f(x)\le0$ whenever $x\le0$`. Not `$n$ is even if $n=0$ or $n=2k$ for some integer $k$`, `$ab=0$ if $a=0$ or
      -- $b=0$ for all $a$ and $b$`, `$x^2>1$ if $x>1$ or $x<-1$ for all real numbers $x$`)
      let other : Bool := (if rs.length > 1 then rs.getLast? else none).any fun c =>
        let own := newIn e rs.dropLast
        let before := rs.dropLast.flatMap (·.names e)
        let bare := match c.body with | [.mt ts] => Natural.bareOn own ts | _ => false
        let again (t : Scope) : Bool := if t.kind == .some then meet t.own own else
          !(t.own.any fun v => (lettersIn cur).contains v && !before.contains v) && (meet t.own own || !meet own (c.names e))
        -- (`$f(x)\ge0$ whenever $x>0$ or $f(0)=1$`, `… or there is $z$ with $f(z)=0$`: nothing of the condition before it, as behind `and` in `apartFrom`)
        let named := c.names e ++ ((c.tail.map (·.names)).getD [])
        let apart := !h.head?.any (·.key == w!"either") && !meet own named && (newIn e [c]).isEmpty && (e.beside cur own named).isSome
        c.op == .or && !c.comma && !own.isEmpty && (apart || (c.fronts.isEmpty && !bare && ((after (ph!"unless" :: conditionWords) (r.drop h.length)).isSome || c.tail.any again)))
      if other && !e.lenient then unclear unclearAlternative
      let (h, rs, new) := if other then (h.take (h.length - 1 - (h.reverse.takeWhile (·.key != w!"or")).length), rs.dropLast, newIn e rs.dropLast) else (h, rs, new)
      -- (`$x^2>1$ if $x>1$ and it is clear that $x^2\ge0$` with a new letter)
      if !e.lenient && !new.isEmpty && (rs.drop 1).any (fun r => r.stated && !r.comma) then unclear unclearLinks
      if new.isEmpty then return (cur, none, some (.cond, comma, r))
      -- (`$a+1<b+1$ if $a<b$, for all real numbers $a$ and $b$`, `$a+b+c>0$ if $a>0$, $b>0$ and $c>0$ for all real numbers $a$, $b$ and $c$`: the range behind the condition
      -- says what its letters are, and is one of the whole statement, as behind `if and only if`. Not `$f(x)>0$ if $x>0$, $f(0)=0$ and $f(x)<0$ for all $x<0$`: the first
      -- condition introduces all letters of the first statement)
      let list := if h.length == 1 then restOfList (r.drop 1) else []
      let last := r.drop (h.length + list.length)
      if !list.isEmpty || last.head?.any (·.key == [44]) then
        if let .ok (some (s, _)) := rangeAt cond e (dropComma last) then
          if s.kind == .all && (new ++ (freeIn e list).filter (!e.known.contains ·)).all s.own.contains &&
              (list.isEmpty || s.own.any fun v => (lettersIn cur).contains v && !new.contains v) then return (cur, none, some (.cond, comma, r))
      let behind := r.drop h.length
      let iffBehind := (after iffWords behind).isSome
      -- (`$f(x)=1$ whenever $x\ge0$ and $f(x)=0$ if and only if $a>0$`, as with letters in force)
      if !e.lenient && rs.length > 1 && (iffBehind || (after [ph!"only if", ph!"only when"] behind).isSome) then unclear unclearLinks
      -- (`$f(x)=1$ whenever $x\ge0$ and $f(x)=0$ whenever $x<0$`: two statements, as with letters in force, `combine`)
      let (h, rs, new) : Items × List Run × List Codes := match rs with
        | [b, c] =>
          let own := newIn e [b]
          if !own.isEmpty && b.fronts.isEmpty && b.tail.isNone && b.done.isNone && b.group.isEmpty && c.op == .and && !c.drawn &&
              (h[b.body.length]?).any (·.key == w!"and") && !iffBehind && (after conditionWords behind).isSome then
            (h.take b.body.length, [b], own)
          else (h, rs, new)
        | _ => (h, rs, new)
      match hypoNew f e h rs new with
      | .ok s =>
        -- (`$x^2>0$ if $x>0$, and $x\ne1$`, as behind a range, `Natural.statementOrCondition`)
        if let [.ot _, a, .mt φ] := (r.drop h.length).take 3 then
          if !e.lenient && a.isIn [w!"and", w!"but"] && Natural.comparesAlone e.known new φ && Natural.endsBefore (r.drop (h.length + 3)) then
            unclear (unclearCondition (((Natural.letters φ).find? new.contains).getD []))
        return (cur, some { s with given := (givenIn e rs new).map fun g => { g with words := h }, hard := s.hard || ends.isSome || !onward.isEmpty, apart := ends.isSome },
          ← next (r.drop h.length))
      -- (`$n^2$ is even if $n$ is even, and $n^2\ge0$`, where nothing introduces `n`: the condition is one of the first statement alone, as with letters in force)
      | .error .unread => if (r.drop h.length).head?.any (·.key == [44]) then return (cur, none, some (.cond, comma, r)) else unread
      | .error (.unclear msg) => unclear msg
    | some (op, comma, r) =>
      -- (`$a>1$ if and only if $f(x)>0$ for any $x\in S$`: for all of them or for one)
      if op.isLink && op != .implies && op != .imply && !e.lenient then checkAny (r.takeWhile (·.key != [44]))
      if op.isLink && op != .implies && op != .imply && !e.lenient then checkDrawn (r.takeWhile (·.key != [44]))
      return (cur, none, some (op, comma, r))
    | none => scan f e (cur ++ [i]) rest

/-- What the condition `h` says of a statement. -/
def hypo : Nat → Env → Items → R Scope
  | 0, _, _ => unread
  | f + 1, e, h => do
    if !e.lenient then checkAny h
    if !e.lenient then checkDrawn h
    -- (`if $x$ is a real number such that $x>0$ and $x<1$, or $x=-2$, then …`: all of it is the condition of `x`)
    if let some (a, c) := beSuch h then
      if saysWhich e.known a c then (if e.lenient then unread else unclear unclearOr)
      let both : R Scope := do
        let s ← hypo f e a
        let t ← hypo f (e.with s.own) c
        return { s with
          own := s.own ++ t.own
          names := (s.names ++ t.names.filter (!s.own.contains ·)).eraseDups
          wrap := fun x => s.wrap (t.wrap x)
          hard := true }
      return ← match both with
        | .error .unread => if e.lenient then unread else unclear unclearSuch
        | r => r
    let rs ← settle e (← runs f e.inside .and false h)
    let new := newIn e rs
    -- (the conditions one by one: what each is about)
    let cond (r : Run) : Cond :=
      let letters := (r.names e).filter e.vars.contains
      let whole := r.fronts.isEmpty && r.tail.isNone && r.done.isNone
      { letters, sort := if whole then sortOf r.body else 4, bounds := if whole then boundsSaid r.body else [], heads := (if whole then (match r.body with
          | [.mt ts] => headsOf ts
          | is => lettersIn (is.takeWhile fun i => !i.isIn verbWords)) else letters).filter letters.contains }
    if new.isEmpty then
      let g ← eval f e .inner rs
      return { kind := .cond, wrap := .ifClause g.clause, names := g.names, conds := rs.map cond, hard := g.hard || grouped e rs }
    return { ← hypoNew f e h rs new with given := givenIn e rs new, conds := (rs.filter fun r => !meet (r.names e) new).map cond }

/-- A condition that introduces the letters `new`: its statements one after the other, each about the letters before it. `if $x$ and $y$ are integers`
about an `x` in force says of `x` that it is one, and introduces `y`. Where only the condition of an earlier sentence has introduced `x` (`loose`), these
words introduce it anew: it stays among the binders, and `Compile.renewals` ends the older one. -/
def hypoNew : Nat → Env → Items → List Run → List Codes → R Scope
  | 0, _, _, _, _ => unread
  | f + 1, e, h, rs, new => do
    let frame (e : Env) (is : Items) : R (List Bind × List Clause) :=
      match around e (say (posOf is) ph!"if" ++ is ++ say (posOf is) ph!"," ++ [markItem (posOf is)]) with
      | some ([], [h]) => match realBound h with | some φ => .ok ([.ifCond φ], []) | none => unread
      | some (bs, hs) => if bs.isEmpty then unread else .ok (bs.map newBind, hs)
      | none => unread
    let hard := grouped e rs
    let inForce (e : Env) : List Codes := e.vars.filter fun v => e.own.contains v || !e.loose.contains v
    -- (`if $x>0$ and $x<1$, or $x=-2$, then …`: the forms of the grammar do not look at the commas. The letters range over the numbers with the
    -- condition, as in `if $x=1$ or $x=2$, then …`)
    if !e.lenient && rs.any (·.op == .or) && !rs.any (·.op.isLink) then
      if !plainGroups rs (← eval f { e.with new with skeleton := true } .inner rs).clause then
        let g ← eval f (e.with new) .inner rs
        let wrap : Clause → Clause := match formulaOf 12 g.clause with
          | some φ => Clause.under (.ifCond φ)
          | none => Clause.ifClause g.clause
        return { kind := .cond, own := new, names := g.names.filter (!new.contains ·), large := has [w!"sufficiently", w!"enough"] h, wrap, hard := true }
    let rs ← spans f (e.with new) .inner rs
    let names := (rs.flatMap (·.names e)).eraseDups.filter (!new.contains ·)
    if (rs.drop 1).all fun r => r.op == .and || r.op == .list then
      let (_, wraps) ← rs.foldlM (fun (acc : Env × List (Clause → Clause)) r => do
        let (e, ws) := acc
        let ls := newIn e [r]
        if ls.isEmpty then
          let g ← one f e .inner { r with op := .and, comma := false }
          return (e, ws ++ [Clause.ifClause g.clause])
        else
          if !r.fronts.isEmpty || r.done.isSome || !r.group.isEmpty then unread
          let (bs, hs) ← frame e r.body
          -- (`if $x>0$ and $x$ and $y$ are real numbers` about an `x` in force: the words would bind another `x`, without `x>0`)
          let before := (rs.takeWhile fun s => s.body != r.body).flatMap (·.names e)
          let about := aboutOf r.body
          if bs.any (fun b => match b with | .noun _ | .many _ => true | _ => false) && about.any fun n => !ls.contains n && before.contains n then unread
          let (held, bs) := heldBy about ls (inForce e) bs
          if !held.isEmpty && bs.isEmpty then unread
          let hs := held.map (fun x => Clause.isA (.id x.1) x.2 false) ++ hs
          return (e.with ls, ws ++ [fun c => bs.foldr Clause.under (hs.foldr Clause.ifClause c)])) (e, [])
      return { kind := .cond, own := new, names, large := has [w!"sufficiently", w!"enough"] h, wrap := fun c => wraps.foldr (fun w c => w c) c, hard }
    else
      if rs.any fun r => !r.fronts.isEmpty || r.done.isSome then unread
      let (bs, hs) ← frame e h
      if !(heldBy (rs.flatMap fun r => aboutOf r.body) new (inForce e) bs).1.isEmpty then unread
      let large := has [w!"sufficiently", w!"enough"] h
      return { kind := .cond, own := new, names, large, wrap := fun c => bs.foldr Clause.under (hs.foldr Clause.ifClause c), hard := true }

/-- One statement with what stands in front of it and after it. -/
def one : Nat → Env → Place → Run → R Got
  | 0, _, _, _ => unread
  | f + 1, e, pl, r => do
    match r.tail with
    | some t =>
      -- (`$e$ is the element of $G$ with $ex=x$ whenever $x\in G$`)
      if !e.lenient && describes t.own (r.group ++ r.body) then unclear unclearDescribed
      -- (the letters of a range, and of what stands in front, are in force in the statement: `for every $a>0$ the equation $x^2=a$ has …` is not
      -- about an unknown `a`)
      let r' := { r with tail := none }
      if r.introduces t then
        -- (`every $x\in A$ satisfies $x<y+z$ for all $y>x$ and all $z>y$`: the range is read again, with the letter of the phrase in force)
        let cond (e : Env) (is : Items) : Option Got := match (do eval f e .inner (← settle e (← runs f e.inside .and false is)) : R Got) with | .ok g => some g | .error _ => none
        let e' := e.with (r.fronts.flatMap (·.own))
        let is := r.group ++ r.body
        let parts (is : Items) : Option (Scope × Items) := match everyParts e' is with
          | some (q, b, _) => (phrase e' q).map (·, b)
          | none => if is.head?.any (·.key == w!"for") then quantFront cond e' is else none
        -- (`all $x\in A$ satisfy …`: in the words `for all $x\in A$, we have …`)
        let some (s, b) := (parts is).orElse fun _ => if is.head?.any (·.key == w!"all") then (wordings e' is).findSome? parts else none | unread
        if s.kind != .all then unread
        let e' := e'.with s.own
        let some u := quantifier cond e' t.words | unread
        if r.done.isSome || u.own.isEmpty || meet u.own s.own || r.fronts.any fun v => meet v.names u.own then unread
        let g ← one f e' pl { r with group := [], fronts := [], body := b, tail := some u }
        return r.fronts.foldr Scope.on (s.on { g with hard := g.hard || r.above t })
      -- (`every $x\in A$ satisfies $x<k$ for some integer $k$`: such a `k` for each `x`)
      if r.above t then
        let e' := e.with (r.fronts.flatMap (·.own))
        let some (q, b, _) := everyParts e' (r.group ++ r.body) | unread
        let some s := phrase e' q | unread
        if r.done.isSome || meet t.own s.own || r.fronts.any fun u => meet u.names t.own then unread
        let g ← one f (e'.with s.own) pl { r with group := [], fronts := [], body := b }
        return r.fronts.foldr Scope.on (s.on { g with hard := true })
      if r.fronts.any fun s => meet s.names t.own then return t.on (← one f (e.with t.own) pl r')
      if !t.own.isEmpty && !meet (r'.names e) t.own then unread
      let g := t.on (← one f (e.with (t.own ++ r.fronts.flatMap (·.own))) pl { r' with fronts := [] })
      -- (`Suppose that for every $x\in A$ we have $x<k$ for some integer $k$`: such a `k` for each `x`)
      return r.fronts.foldr Scope.on { g with hard := g.hard || r.fronts.any (·.ordered t) }
    | none =>
      let g ← match r.done with
        | some g => pure g
        | none => atom (e.with (r.fronts.flatMap (·.own))) (r.group ++ r.body)
      return r.fronts.foldr Scope.on g

/-- The statements, each range after one of them put on those that it is about: from the first that names one of its letters. -/
def spans : Nat → Env → Place → List Run → R (List Run)
  | 0, _, _, _ => unread
  | f + 1, e, pl, rs => do
    let some i := rs.findIdx? (·.tail.isSome) | return rs
    let r := (rs[i]?).getD default
    let t := r.tail.getD default
    let start := match (List.range i).reverse.find? fun j => (rs[j]?).any (·.closed) with | some j => j + 1 | none => 0
    if t.own.isEmpty && i > start && r.weight == 1 && !e.lenient then unclear unclearCond
    -- (`$n^2>1$ if $n$ is odd for $n>1$`, `$n>2$ if and only if $n^2>4$, for $n>0$` with `n` in force: a bound for the whole statement, not a part of its
    -- condition; back to the comma in front of `B` in `A, and B if C for $n>1$`. Not a bound on a letter that the condition itself introduces, `$f(1)=5$ if for all $x$ and $y$
    -- we have $f(x)<f(y)$ for $x<y$`)
    let over : Bool := t.own.isEmpty && i > start && !e.lenient && !meet t.names (r.fronts.flatMap (·.own)) && match r.op with | .cond | .unless | .iff => true | _ => false
    let last : Nat := if !over then i else if r.comma then start else ((List.range i).reverse.find? fun j => j > start && (rs[j]?).any (·.comma)).getD start
    if over && ((rs.take (i + 1)).drop (last + 1)).any (!·.fronts.isEmpty) then unclear unclearCond
    -- (`Every real number $x>0$ satisfies $x<y$ for all $y>x$ and $x<2z$ for all $z>x$.`: the `x` of the second range is the one of the subject before it)
    if !e.lenient && (rs.take i).any fun s => meet s.again (t.uses.filter t.own.contains) then unclear unclearReach
    let first (p : Run → Bool) : Option Nat := (List.range (i + 1)).find? fun j => j ≥ start && (t.own.isEmpty && j == last || (rs[j]?).any p)
    -- (`$f(0)=1$, $\int_0^1f(x)\,dx=1$, and $f(x)\ge0$ for all $x\ge0$`: the second one has an `x` of its own)
    -- (`$a<b$ and $f(x)\ge0$ for all $x\in[a,b]$` about new letters `a` and `b`: the first statement says something of the set and names no `x`. Under the range it would say nothing
    -- where the set is empty)
    let elements := if t.kind == .all then elementsOf t.own t.words else []
    let under (s : Run) : Bool := (if elements.isEmpty then t.own else elements).any (s.leaves e)
    let some k := first under <|> (first fun s => t.own.any (s.leaves e)) <|> (first fun s => meet (s.names e) t.own) | unread
    -- (`$f(x)\ge0$, with $f(x)=1$ for $x>1$`, where nothing else introduces `x`. `$x<y$, with $y<3$ for some $y$` is about one `y`, and
    -- `$\lim_{x\to\infty}f(x)=1$, with $f(x)\ge1$ for $x\ge1$` about no `x` before the comma)
    let k := if r.goesOn then ((List.range i).find? fun j => j ≥ k && (rs[j]?).any fun s => t.own.any (s.leaves e)).getD i else k
    if r.goesOn && !(rs[k]?).any (·.goesOn) && (t.kind != .some || t.many) && !e.lenient then unclear unclearWith
    -- (`$f(x)>0$ for all $x\in X$, and moreover $f(x)<1$`: nothing else binds the letter of the second statement. `$a_n>0$ for all $n\ge1$, and
    -- $\lim_{n\to\infty}a_n=0$` has an `n` of its own there)
    let more := (rs.drop (i + 1)).takeWhile fun s => (s.op == .and || s.op == .list) && s.fronts.isEmpty && s.tail.isNone && under s
    -- (`$f(x)\le1$ for all $x\in[0,M]$, and $M>0$` about a new `M`)
    let bounded (s : Run) : Option Codes := match s.body with
      | [.mt ts] =>
        let vs := headsOf ts
        if elements.isEmpty || !(s.op == .and || s.op == .list) || !s.fronts.isEmpty || !isStatement ts || !vs.all t.own.contains then none else vs.find? (s.leaves e)
      | _ => none
    if let some v := (if e.lenient then none else (rs[i + 1 + more.length]?).bind bounded) then unclear (unclearOuter v)
    if !more.isEmpty && (rs[i + 1 + more.length]?).any (·.op.isLink) then unread
    -- (`For every $x\in A$ we have $f(x)>0$, and $f(x)<1$ for every $x\in B$, and $f(x)\ne2$`: which `x`?)
    if !more.isEmpty && meet r.again t.own && !e.lenient then unclear unclearReach
    -- (`$f(x)\ge0$, with $f(x)=0$ for $x\ge1$`: nothing says for which `x` the first statement holds)
    if k < i && !t.parted && !e.lenient && ((rs.take (i + 1)).drop (k + 1)).any (·.going) then unclear unclearWithRange
    let n := more.length
    let grp := (rs.drop k).take (i + 1 - k + n)
    if k < i && meet r.again t.own && !e.lenient then unclear unclearReach
    -- (`$x^2=1$ if and only if $x=\pm1$, and $x^2>1$ for all $x>1$`: the equivalence says something of every number `x` alone too. Not `… for all integers $x$`, which says what `x` is.
    -- `$x\in A$ if and only if $x\in B$, and $f(x)>0$ for all $x\in A$`: under the range the equivalence would say less. So would `$n^2$ is even if $n$ is even, and $n^3>1$ for
    -- all $n>1$`)
    let linked (s : Run) : Bool := t.own.any (s.leaves e)
    -- (`$f(x)=0$ if and only if $x=0$, and $f(x)\le1$ for all $x\in[0,1]$`, where `f` is defined on `[0,1]`: the `x` of the equivalence lies there too)
    let natural (rs : List Run) : Bool := match t.wrap .absurd with
      | .under (.every _ d) _ => e.domains.any fun (f, d') => Math.sameTerm 32 d' d && rs.any fun s => (s.names e).contains f
      | _ => false
    -- (`$f(x)>0\iff x>0$, and $f(x)<1$ for all $x<1$` after `Let $x$ be a frobnicated gadget.`: the forms do not read the equivalence as one about every `x`)
    let complete (j : Nat) : Bool :=
      (grp[j]?).any (fun s => linked s && (s.links t.own || (s.isEquivalence && t.own.any e.unread.contains) || ([Op.iff, .only, .implies, .imply, .cond, .unless].contains s.op && (grp.take j).any linked))) && !natural (grp.take (j + 1)) &&
        ((grp.drop (j + 1)).take (i - k - j)).any fun s => s.comma && !s.op.isLink
    if !e.lenient && !t.parted && (t.narrows || grp.any fun s => (setsIn s.body).any (setsIn t.words).contains) && (List.range grp.length).any complete then unclear unclearRangeBeside
    -- (`There is $x$ with $x^2=a$ if and only if $a\ge0$, for every $a$`: one `x` for all `a`, or the existence as one side of the equivalence? So it is where what stands behind
    -- the link does not name the object. `there is $x$ with $x\ge a$, for every $a$` is about one `x`)
    let there : List Codes := ((rs.take (k + 1)).drop start).flatMap fun s => (s.fronts.filter (·.kind == .exist)).flatMap (·.own)
    let about : Bool := ((rs[k]?).any fun s => s.fronts.any (·.kind == .exist)) || (rs[k]?).any fun s => there.any (s.leaves e)
    let other := (grp.drop 1).dropWhile fun s => !(s.op.isLink || s.op == .or)
    -- (`there is $\delta>0$ such that $\lvert x-y\rvert<\delta$ implies $B$ for all $x,y$`: `implies` behind `such that` joins two statements about one `\delta`, and the range is one of both)
    let within : Bool := other.head?.any (·.implied) && !((rs.take (k + 1)).drop start).any (fun s => s.fronts.any fun x => x.kind == .exist && x.object) &&
      (rs[k]?).any fun s => there.any (lettersIn s.body).contains
    if !e.lenient && !t.own.isEmpty && !there.isEmpty && about && !within && !other.isEmpty && !other.any (fun s => there.any (s.leaves e)) then unclear unclearRangeOver
    -- (`every $x\in A$ satisfies $x<k$ for some integer $k$`: the range stands under the words of its own statement, `one`)
    let alone := k == i && n == 0 && (r.above t || r.introduces t)
    if !alone && grp.any fun s => s.introduces t || (s.above t && meet (s.names e) t.own) then unread
    -- (`$e$ is the element of $G$ with $ex=x$, and $ey=y$ for all $x,y\in G$`)
    if !e.lenient && grp.any (fun s => describes t.own (s.group ++ s.body)) then unclear unclearDescribed
    let r0 := (rs[k]?).getD default
    -- (not across what joins them more loosely than what stands before)
    if k > start && (grp.drop 1).any (·.weight > r0.weight) then unread
    if (grp.drop 1).any (!·.fronts.isEmpty) then unread
    let inFront := r0.fronts.any fun s => meet s.names t.own
    let grp := grp.zipIdx.map fun (s, j) =>
      let s := if j == 0 then { s with op := .and, comma := false, fronts := if inFront then s.fronts else [] } else s
      if j + k == i && !alone then { s with tail := none } else s
    if alone && inFront then unread
    -- (`$f(0)=1$, $f(x)>0$, $f(x)<2$ for $x\in A$`: statements beside each other, and the first one does not name `x`)
    let beside := k > start && grp.length > 1 && (grp.drop 1).all fun s => s.op == .list && s.tail.isNone
    let g ← if alone then eval f e .inner (grp.map fun s => { s with fronts := [] })
      else if beside then (do return t.on (joinAll .and (← grp.mapM fun s => eval f (e.with t.own) .inner [{ s with op := .and, comma := false }])))
      else (do return t.on (← eval f (e.with t.own) .inner grp))
    let whole := k == 0 && i + 1 == rs.length && n == 0
    let easy := pl == .claim && rs.length == 2 && k == 1 && t.kind != .cond && !r.comma && !r.op.isLink
    -- (`$f(x)<1$ if $f(0)<1$ for $x>0$`, as with `for all $x>0$`: the forms of the grammar read the range as a part of the condition. Not where one of its letters stands in
    -- the condition alone, `$f(x)<1$ if $f(y)<1$ for $y>0$ and $x>0$`)
    let claim := grp.take 1 ++ (grp.drop 1).takeWhile (!·.op.isLink)
    let inCondition := claim.length < grp.length && t.kind != .some && (t.own.isEmpty ||
      ((t.words[1]?).any (·.isM) && t.own.all fun v => claim.any (·.leaves e v) || !grp.any (·.leaves e v)))
    let g := { g with hard := g.hard || !(whole || easy) || inCondition || (t.kind == .some && grp.length > 1 && pl != .claim) || r0.fronts.any (·.ordered t) }
    -- (`$s\ge0$, $x\ge-s$ and $x\le s$ for all $x\in A$`: the last word of the list stands under the range)
    let lastOp : Option Op := if r0.op == .list && grp.length > 1 then (grp.getLast?.map (·.op)).filter (fun o => o == .and || o == .or) else none
    let r' : Run := { op := r0.op, comma := r0.comma, drawn := r0.drawn, fronts := if inFront then [] else r0.fronts, closed := true, lastOp, done := some g,
                      again := againOf grp }
    spans f e pl (rs.take k ++ [r'] ++ rs.drop (i + 1 + n))

/-- The statements with those of the first display as one statement. -/
def shown : Nat → Env → List Run → R (List Run)
  | 0, _, _ => unread
  | f + 1, e, rs => do
    let some i := (List.range rs.length).find? fun i => (rs[i + 1]?).any (·.inside) | return rs
    let some r := rs[i]? | unread
    let more := (rs.drop (i + 1)).takeWhile (·.inside)
    let next := rs[i + 1 + more.length]?
    -- (`A if \[B\quad\text{and hence}\quad C\]`)
    if more.any (·.drawn) && (r.op.isLink || next.any fun s => s.op.isLink && s.op != .cond && s.op != .unless) then unclear unclearDrawn
    let g ← eval f (e.with (r.fronts.flatMap (·.own))) .inner
      ({ r with op := .and, comma := false, drawn := false, fronts := [], that := false, thatIn := false } :: more.map fun s => { s with inside := false })
    return rs.take i ++ [{ op := r.op, comma := r.comma, drawn := r.drawn, fronts := r.fronts, that := r.that, thatIn := r.thatIn,
                           done := some { g with hard := true }, again := againOf (r :: more) }] ++ rs.drop (i + 1 + more.length)

/-- The clause of several statements. -/
def eval : Nat → Env → Place → List Run → R Got
  | 0, _, _, _ => unread
  | f + 1, e, pl, rs => do
    if rs.length ≤ 1 then
      match rs with
      | [r] => one f e pl r
      | _ => unread
    else
    -- (some of the statements stand in one display with the words between them. The words group them as they do in the line. Where they leave it open, the
    -- display says what belongs together; where the display puts together what the words do not, the sentence has two readings)
    if (rs.drop 1).any (·.inside) then
      let line := rs.map fun r => { r with inside := false }
      if e.lenient || (rs.drop 1).all (·.inside) then return ← eval f e pl line
      let e' := { e with skeleton := true }
      match (eval f e' pl line, (do eval f e' pl (← shown f e' rs) : R Got)) with
      | (.ok a, .ok b) =>
        if !sameGrouping a.clause b.clause then unclear unclearDisplay
        return { ← eval f e pl line with hard := true }
      | (.ok _, .error .unread) => return { ← eval f e pl line with hard := true }
      -- (the display does not say what a chain of equivalences means, nor whether a range behind the next statement is about its statements too)
      | (.error (.unclear msg), .ok _) => if msg == unclearChain || msg == unclearRangeBeside then unclear msg else return ← eval f e pl (← shown f e rs)
      | (.error .unread, .ok _) => unclear unclearDisplay
      | (_, .error (.unclear msg)) | (.error (.unclear msg), _) => unclear msg
      | (.error .unread, .error .unread) => unread
    else
    let put (k n : Nat) (r : Run) : List Run := rs.take k ++ [r] ++ rs.drop (k + n)
    -- `Suppose that A and that B if C`: the statements between two `that`
    if (rs.drop 1).any (·.that) then
      let bs := blocks (·.that) rs
      let os := (bs.drop 1).map fun b => (b.head?.map (·.op)).getD .and
      let o := os.getLast?.getD .and
      if !e.lenient && os.any fun p => p != o && p != .list then unclear unclearMix
      if !(o == .and || o == .or) then unread
      let g := joinAll o (← bs.mapM (eval f e pl))
      return { g with hard := g.hard || bs.any (·.length > 1) }
    -- `both A and B`, `either A or B`: one statement
    -- (the last one first: `either A or both B and C`)
    if let some i := (List.range rs.length).reverse.find? fun i => (rs[i]?).any (!·.group.isEmpty) then
      let r := (rs[i]?).getD default
      let want : Op := if r.group.head?.any (·.key == w!"both") then .and else .or
      -- (`either A and B, or C`, `either A, B, or C`, `either A and B or C`: `or` ends what `either` begins)
      let behind := rs.drop (i + 1)
      let commas := behind.filter (·.comma)
      let r0 : Run := { r with group := [], fronts := [], op := .and, comma := false }
      let first := behind.takeWhile fun s => !s.comma && s.op == .and
      if want == .or && !commas.isEmpty && commas.all (fun s => s.op == .or || s.op == .list) && (commas.getLast?).any (·.op == .or) &&
          (behind[first.length]?).any (·.comma) then
        let g ← eval f e .inner (r0 :: behind)
        return ← eval f e pl (rs.take i ++ [{ op := r.op, comma := r.comma, drawn := r.drawn, fronts := r.fronts, done := some { g with hard := true },
                                              again := againOf (r :: behind) }])
      -- (`either A, B or C, and D`: a list up to its `or`. `either A, B or C and D`, `either A, B and C or D`: open)
      let items := if want == .or then behind.takeWhile (·.op == .list) else []
      if !items.isEmpty then
        let some o := behind[items.length]? | unread
        let y := (behind.drop (items.length + 1)).takeWhile fun s => !s.comma && (o.comma || s.op == .or)
        let more := behind.drop (items.length + 1 + y.length)
        if o.op != .or || more.any fun u => u.weight == 1 || u.op == .or || u.op == .list then
          if e.lenient then return ← eval f e pl (put i 1 { r with group := [] })
          unclear unclearInner
        let g ← eval f e .inner (r0 :: items ++ o :: y)
        return ← eval f e pl (rs.take i ++ [{ op := r.op, comma := r.comma, drawn := r.drawn, fronts := r.fronts, done := some { g with hard := true },
                                              again := againOf (r :: items ++ o :: y) }] ++ more)
      if want == .or then
        if let some j := behind.findIdx? (·.op == .or) then
          let o := (behind[j]?).getD default
          if (j > 0 || o.comma) && (behind.take j).all (·.op == .and) then
            -- (behind a comma the second alternative goes on up to the next comma: `either A and B, or C and D, and E`)
            let y := if o.comma then (behind.drop (j + 1)).takeWhile fun s => !s.comma else []
            -- (`either A and B or C or D`)
            let y := if o.comma then y else (behind.drop (j + 1)).takeWhile fun s => !s.comma && s.op == .or
            let more := behind.drop (j + 1 + y.length)
            if !e.lenient && !o.comma && more.head?.any (fun u => u.weight == 1 && u.op != .or) then unclear unclearMix
            -- (`either A, or B, C and D`)
            if more.any fun u => u.op == .or || u.op == .list then
              if e.lenient then return ← eval f e pl (put i 1 { r with group := [] })
              unclear unclearInner
            let g ← eval f e .inner (r0 :: behind.take j)
            let g' ← eval f e .inner ({ o with op := .and, comma := false } :: y)
            return ← eval f e pl (rs.take i ++ [{ op := r.op, comma := r.comma, drawn := r.drawn, fronts := r.fronts,
                                                  done := some { joinAll .or [g, g'] with hard := true }, again := againOf (r :: behind) }] ++ more)
      match rs[i + 1]? with
      | some s =>
        if s.op != want || s.comma || !s.fronts.isEmpty then unread
        -- (`either A or B or C`: up to the last statement that the same word joins)
        let more := if s.tail.isSome then [] else (rs.drop (i + 2)).takeWhile fun u => u.op == want && !u.comma && u.fronts.isEmpty && u.tail.isNone && u.group.isEmpty
        -- (`either A or B and C`)
        if !e.lenient && (rs[i + 2 + more.length]?).any fun u => u.weight == 1 && u.op != want then unclear unclearMix
        -- (`$ab=0$ if and only if either $a=0$ or $b=0$ for all real numbers $a$ and $b$`: a statement in front names these letters too, so the range is one of all of them, `spans`)
        let t := s.tail.filter fun t => (rs.take i).any fun u => t.own.any (u.leaves e)
        let (e', s') := match t with | some t => (e.with t.own, { s with tail := none }) | none => (e, s)
        let g ← eval f e' .inner ({ r with group := [], fronts := [], op := .and, comma := false } :: s' :: more)
        return ← eval f e pl (put i (2 + more.length) { op := r.op, comma := r.comma, drawn := r.drawn, fronts := r.fronts, tail := t, done := some { g with hard := true },
                                                        again := againOf (r :: s :: more) })
      | none => return ← eval f e pl (put i 1 { r with group := [], body := r.group ++ r.body })
    -- `A and B hold`: one statement
    if let some i := rs.findIdx? (holdOf · |>.isSome) then
      let some r := (rs[i]?).bind holdOf | unread
      -- (from the start of the list, or of what `and` joins without a comma)
      let rec back : Nat → Nat → Nat
        | 0, j => j
        | n + 1, j =>
          let s := (rs[j]?).getD default
          if j == 0 || s.op.isLink || s.op == .or || (s.comma && s.op == .and && j < i) then j else back n (j - 1)
      let k := back (i + 1) i
      if k == i then unread
      let r0 := (rs[k]?).getD default
      let grp := { r0 with fronts := [] } :: ((rs.drop (k + 1)).take (i - k - 1)) ++ [{ r with tail := none }]
      if (grp.any fun s => !s.fronts.isEmpty || s.tail.isSome) then unread
      let g := joinAll .and (← grp.mapM fun s => one f e .inner s)
      return ← eval f e pl (put k (i + 1 - k) { op := r0.op, comma := r0.comma, drawn := r0.drawn, fronts := r0.fronts, tail := r.tail, done := some { g with hard := true },
                                                again := againOf (r0 :: grp) })
    -- `A, B and C imply D`: the list is the premise
    if let some j := rs.findIdx? (·.op == .imply) then
      let rec start : Nat → Nat → Nat
        | 0, i => i
        | n + 1, i =>
          let s := (rs[i]?).getD default
          if i == 0 || s.op.isLink || s.op == .or || (s.comma && s.op == .and && i + 1 < j) then i else start n (i - 1)
      let k := start j (j - 1)
      let r0 := (rs[k]?).getD default
      let grp := { r0 with fronts := [] } :: (rs.take j).drop (k + 1)
      if (grp.drop 1).any (·.op == .list) then
        if grp.any (fun s => !s.fronts.isEmpty || s.tail.isSome) then unread
        let g := joinAll .and (← grp.mapM fun s => one f e .inner s)
        let one := { op := r0.op, comma := r0.comma, drawn := r0.drawn, fronts := r0.fronts, done := some { g with hard := true }, again := againOf (r0 :: grp) }
        return ← eval f e pl (rs.take k ++ one :: { (rs[j]?).getD default with op := .implies } :: rs.drop (j + 1))
    -- (`there is $y$ such that if $a>1$, then $P$, and $Q$ if $a<0$`)
    if !e.lenient && (List.range rs.length).any (fun i => (rs[i]?).any fun r => r.fronts.any (·.kind == .exist) &&
        (r.fronts.reverse.takeWhile (·.kind != .exist)).any fun s => (rs.drop (i + 1)).any (s.repeatedBy ·)) then unclear unclearReach
    -- a range after a statement: of the statements from the first that names one of its letters
    if rs.any (·.tail.isSome) then return ← eval f e pl (← spans f e pl rs)
    -- what stands in front of a statement: of it and of those after it
    if let some i := rs.findIdx? (!·.fronts.isEmpty) then
      let r := (rs[i]?).getD default
      let own := r.fronts.flatMap (·.own)
      let all := rs.drop (i + 1)
      let last := (r.fronts.getLast?.map (·.kind)).getD .all
      -- (what stands in front of `there is …`, and the letters from there on: `for every $x\in A$ there is no $y\in B$ with $y>x$ or $x$ is negative`)
      -- (and the words of a subject: `for every integer $n$, every $x\in A$ is positive if $x>n$, and $n<3$`)
      let outer := r.fronts.takeWhile fun s => s.kind != .exist && !s.subject
      let thereIs := r.fronts.any (·.kind == .exist)
      let subject := (r.fronts.getLast?).any (·.subject)
      -- (what stands behind `there is $y$ such that`, in front of its first statement: it is read as in front of a sentence)
      let inside := if thereIs then (r.fronts.reverse.takeWhile (·.kind != .exist)).reverse else []
      let before := r.fronts.take (r.fronts.length - inside.length)
      let mine := if thereIs || subject then (r.fronts.drop outer.length).flatMap (·.own) else own
      let ownIn (ss : List Run) : Bool := ss.any fun s => mine.any (s.leaves e)
      -- (behind a comma, a statement with a condition or a quantifier phrase of its own that names none of the letters)
      let parted (s : Run) : Bool := s.comma && !ownIn [s] && s.op == .and && s.fronts.any (·.kind != .exist)
      -- (up to a statement that introduces the object again: `There is $x\in A$ with $x>0$, and there is $x\in B$ with $x<0$`. What stands in front of
      -- the second statement of `$A$ if $n>3$` ends at the comma, `Scope.reach` for the others)
      -- (`$A$ if and only if for all $x$ we have $B$, provided that $C$`, `$A$, and for all $x$ we have $B$, provided that $C$`: behind a comma the condition is one of
      -- the whole statement, as it is without `for all $x$`)
      let behind (s : Run) : Bool := i > 0 && s.comma && s.op.isLink
      if r.op.isLink && !e.lenient && (all.find? behind).any fun s => ownIn [s] then unclear unclearWhole
      -- (`$A$ if and only if for every $x$ we have $B$, and therefore $C$`, where nothing from `C` on names `x`: `C` stands beside the equivalence. Not the end of a list)
      let beside (j : Nat) (s : Run) : Bool := i > 0 && (r.op.isLink || r.op == .or) && s.comma && s.op == .and && !ownIn (all.drop j) && !(j > 0 && (all[j - 1]?).any (·.op == .list))
      let most := if thereIs || subject then all.findIdx? fun s => meet s.again mine else
        (List.range all.length).find? fun j => (all[j]?).any fun s => (behind s && !ownIn [s]) || (i > 0 && r.op.isLink && parted s) || beside j s
      let rest := all.take (most.getD all.length)
      if (thereIs || subject) && !e.lenient && (all.drop rest.length).any (fun s => meet ((s.names e).filter fun v => !(againOf (all.drop rest.length)).contains v) mine) then
        unclear unclearReach
      let n : Nat ← if !(thereIs || subject) then pure 0 else if subject then do
          -- (`every $x\in A$ is positive if $x>3$, and $B$ is empty`: up to the last statement that names the object, and on to the next word that joins
          -- the statements more loosely than those before it. `satisfies $x>0$ and $x<3$ and $b>1$`: three objects of the verb)
          let named := rest.length - ((rest.reverse.findIdx? fun s => ownIn [s]).getD rest.length)
          let formula (s : Run) : Bool := match s.body with | [.mt ts] => isStatement ts && s.done.isNone && s.fronts.isEmpty | _ => false
          let loose (n : Nat) : Bool := match rest[n]? with
            | some s => (rest.take n).all (fun u => u.weight < s.weight || (u.weight == s.weight && u.op == .and && s.op == .and)) &&
                !(s.weight == 1 && formula s && formula { r with fronts := [] } && (rest.take n).all fun u => u.weight == 1 && formula u)
            | none => true
          let n := ((List.range rest.length).find? fun n => n ≥ named && loose n).getD rest.length
          if (rest.take n).any fun s => s.comma && s.op == .and && s.fronts.any fun u => u.kind == .cond && meet u.names own then unread
          pure n
        else if last != .exist then do
          -- (up to a statement behind a comma with a condition or a quantifier of its own; and `there is $M$ such that for all $x\in A$ we have $x<M$, or
          -- $B$ is empty`: after a comma, what names none of the objects)
          -- (`there is $y$ such that if A, then B, and for every $x\in S$ we have $P$`: the condition behind `such that` is one of `P` too)
          let governed (s : Run) : Bool := inside.any fun t => t.kind == .cond && (t.reach e s == .under || t.reach e s == .unsaid)
          let n := (rest.findIdx? fun s => !governed s && (parted s ||
            -- (`there is $M$ such that if A, then B, and C`: `C` stands under the condition)
            s.comma && !ownIn [s] && last != .cond && (s.op == .and || s.op == .or))).getD rest.length
          if (rest.take n).any fun s => s.comma && s.op == .and && s.fronts.any fun u => u.kind == .cond && meet u.names own then unread
          pure n
        else
          pure (behindSuch ownIn ((r.fronts.getLast?).any (·.object)) rest)
      let (kept, n) : Nat × Nat ← if thereIs || subject then pure (r.fronts.length - outer.length, n) else groupOf e rest r.fronts.reverse
      -- (`For every $x$ we have $A$, and if $B$, then $C$`: the forms read it, unless `A` has a condition in front too; and `If $x>1$, then $A$, but if $x<0$, then $B$` are two
      -- statements, each with its own `x`)
      if !(thereIs || subject) && !r.hasCondition && (rest.take n).any fun s => s.comma && s.op == .and && s.fronts.any fun u => u.kind == .cond && meet u.names own then unread
      -- (what stands in front of the existence, and a statement that it cannot be about)
      if (thereIs || subject) && outer.any (·.endsBefore e all n) then unclear unclearReach
      let under := rest.take n
      -- (`For every $x\in A$ we have $P$, and if $B$, then $Q$, and for every $y\in S$ we have $R$`, where `Q` names `x`: the condition is one of `R` too,
      -- which the phrase in front is not about)
      if !e.lenient && (List.range under.length).any (fun j => (under[j]?).any fun s => s.fronts.any fun t => t.kind == .cond &&
          match t.count e (rest.drop (j + 1)) with | .ok (m, _) => j + 1 + m > n | .error _ => false) then unclear unclearReach
      let rest := all
      -- (`there are exactly two integers $k$ with $0<k<3$ or $x>0$`)
      if last == .exist && !e.lenient && (r.fronts.getLast?).any (·.counted) && under.any (fun s => s.op == .or && !s.comma && !ownIn [s]) then unclear unclearCounted
      -- (`there is no $x\in A$ with $x>1$, so $x\le1$`, `there is exactly one $x$ with $x^3=8$, and $x=2$`. Not the end of a list, `with $x>0$, $x<9$, and $x^2=2$`)
      if last == .exist && !e.lenient && (r.fronts.getLast?).any (·.capped) then
        if let some s := (under.zip (r :: under)).findSome? fun (s, s') => if s.comma && s.op == .and && (s.drawn || s'.op != .list) && ownIn [s] then some s else none then
          unclear (unclearCapped ((mine.find? fun v => s.leaves e v).getD (mine.headD [])))
      -- (`there is $x$ such that A and B if C`: a condition of `B`, or of the existence. `A or B if C`: of both)
      if last == .exist && !e.lenient && !under.isEmpty && (rest[n]?).any (fun s => s.op.isLink && !s.comma) then
        let op := ((rest[n]?).map (·.op)).getD .cond
        -- (`there is $k$ such that $k>0$ and $n=2k$ if and only if $n$ is even and positive`: the second side does not name the object, and all that stands before it is about the object)
        let side := (op == .iff || op == .only) && under.all fun s => ownIn [s]
        if !(side || (op == .cond || op == .unless) && under.all fun s => s.op == .or || (s.op == .list && s.lastOp != some .and)) then
          unclear (if op == .iff then unclearIff else if op == .only then unclearOnly else if under.any (·.op == .list) then unclearList else unclearCond)
      -- (`A if and only if for every $x\in S$ we have B and C`, where `C` does not name `x`)
      if last == .all && i > 0 && !e.lenient && under.any (fun s => s.weight == 1 && s.op == .and && !ownIn [s] && s.fronts.isEmpty) then unclear unclearPhrase
      -- (`If $b>7$, then there is an integer $x$ such that $x>0$, and $B$ is not empty.`: what stands in front of the existence is about both)
      -- (`If $n>3$, then for every $x\in A$ we have $P$, and for every $y\in B$ we have $Q$`: the condition is about both statements)
      let outer := r.fronts.take (r.fronts.length - kept)
      if n < rest.length && !outer.isEmpty then
        let g ← eval f (e.with (before.flatMap (·.own))) .inner ({ r with fronts := inside, op := .and, comma := false } :: under)
        let g := (before.drop outer.length).foldr Scope.on g
        let hard := g.hard || subject || !thereIs || !under.isEmpty || (rest[n]?).any (·.op.isLink)
        return ← eval f e pl (put i (n + 1) { op := r.op, comma := r.comma, drawn := r.drawn, fronts := outer, done := some { g with hard }, conditioned := r.hasCondition })
      let whole := i == 0 && n == rest.length
      let g ← eval f (e.with (before.flatMap (·.own))) (if whole && last != .exist then pl else .inner)
        ({ r with fronts := inside, op := .and, comma := false } :: under)
      let g := before.foldr Scope.on g
      -- (the forms of the grammar put the phrase before the second statement too, and leave out the condition)
      let next : Option Run := rest[n]?
      let anew : Bool := next.any (fun s => !s.again.isEmpty) || (!(thereIs || subject) && (under.any parted || next.any fun s => !s.comma && !s.op.isLink))
      -- (`there are exactly two integers $k$ with $0<k<3$, or $x>0$`: the forms put the second statement under the count)
      let beside : Bool := last == .exist && next.any fun s => s.comma && (s.op == .or || (s.op == .and && (r.fronts.getLast?).any (·.counted)))
      let g : Got := { g with hard := g.hard || anew || beside }
      let kinds := r.fronts.map (·.kind)
      -- (`Suppose that for every $x\in A$ we have B and C`, where `C` does not name `x`: the phrase in front is about both, as in a claim)
      -- (`there is no $s$ such that A, B, and C, and D`, where `D` does not name `s`: the forms of the grammar read a list of four)
      let g := { g with hard := g.hard || (last == .exist && under.any (·.op == .list) && (rest[n]?).any (·.op == .and)) ||
        (last == .all && pl != .claim && under.any fun s => !ownIn [s]) || (last == .exist && ((rest[n]?).any (·.op.isLink) || under.any (·.op.isLink))) || (i > 0 && r.comma && last != .exist) ||
        -- (`$A$ and if $P$, then $Q$ and $R$`: the condition is one of both)
        (i > 0 && kinds.contains .cond && !under.isEmpty) ||
        (!under.isEmpty && kinds.contains .exist && kinds.contains .cond) || (!inside.isEmpty && under.any fun s => !s.fronts.isEmpty) || (subject && (rest[n]?).any fun s => match s.op with
          | .cond | .unless => false
          -- (`every $x\in A$ satisfies $x>0$ and $x<9$, or $B$ is empty`)
          | .or => under.any (·.op != .or)
          | _ => true) }
      return ← eval f e pl (put i (n + 1) { op := r.op, comma := r.comma, drawn := r.drawn, done := some g })
    combine f e pl rs

/-- The clause of several statements with nothing in front of them and after them: the commas first, then the conditions and equivalences, then
`and` and `or`. -/
def combine : Nat → Env → Place → List Run → R Got
  | 0, _, _, _ => unread
  | f + 1, e, pl, rs => do
    if e.lenient then return joinAll .and (← rs.mapM fun r => one f e .inner { r with op := .and, comma := false })
    let sub (rs : List Run) : R Got := eval f e pl rs
    let inner (rs : List Run) : R Got := eval f e .inner rs
    let at' (i : Nat) : Run := (rs[i]?).getD default
    let ix := (List.range rs.length).drop 1
    let isList (os : List Op) : Option Op :=
      -- (`A, B, and C`: the last word says how they are joined)
      match os.getLast?, (os.filter (· != .list)).eraseDups with
      | some o, [o'] => if o == o' then some o else none
      | _, _ => none
    -- `A if B, so C`: `C` follows from all that stands before it
    let last := (ix.filter fun k => (at' k).comma && (at' k).drawn).getLast?
    if let some k := last then
      let later := (rs.drop (k + 1)).filter (·.comma)
      if !later.any (·.op.isLink) then
        if later.any (·.op == .or) then unclear unclearMix
        let g := joinAll .and [← sub (rs.take k), ← sub (rs.drop k)]
        return { g with hard := g.hard || rs.any fun s => s.op.isLink || s.op == .or }
    -- `A and B, if C`: a condition behind a comma
    if let some i := ix.find? fun i => (at' i).comma && (at' i).op.isLink && last.all (· < i) then
      let r := rs.drop i
      -- (`A, so B, if and only if C`: of both, or of `B`)
      if (at' i).op != .cond && (at' i).op != .unless && (rs.take i).any (·.drawn) then unclear unclearIff
      -- (`A iff B, iff C`, `A only if B, only if C`: with the comma too)
      let front := rs.take i
      -- (not `A iff B, that is, iff C`, `Natural.restatedStep`)
      let explained : Bool := ((at' (i - 1)).body.reverse.takeWhile (!·.isM)).any (·.key == [44])
      if (at' i).op == .iff && !explained && ((front.drop 1).any (·.op == .iff) || front.any (·.isEquivalence)) then unclear unclearChain
      if (at' i).op == .only && (front.drop 1).any (·.op == .only) then unclear unclearMany
      -- (`A, if \[B,\quad\text{or}\quad C\] and hence D`)
      if (r.drop 1).any (·.drawn) then unclear unclearDrawn
      let os := (r.drop 1).filterMap fun s => if s.comma then some s.op else none
      -- (`A, if B, and C`: `C` may be one more condition)
      if !os.isEmpty && !(os.contains .list && (isList os).isSome) then
        if os.all fun o => o == .and || o == .or then unclear unclearBehind else unread
      let g := link (at' i).op (← sub (rs.take i)) (← inner r)
      return { g with hard := g.hard || rs.length > 2 || ((at' i).op != .cond && rs.any (·.joinsWords)) }
    let bs := blocks (·.comma) rs
    if bs.length > 1 then
      let os := (bs.drop 1).map fun b => (b.head?.map (·.op)).getD .and
      let linked (b : List Run) : Bool := (b.drop 1).any (·.op.isLink)
      let singles (b : List Run) : List (List Run) := b.map ([·])
      let alternatives (b : List Run) : Bool := b.length > 1 && !linked b && (b.drop 1).all (·.op == .or)
      let closed (b : List Run) : Bool := match b with | [r] => (match r.done with | some g => (match g.clause with | .orC .. => true | _ => false) | none => false) | _ => false
      -- (`A or B, C or D`, `either A or B, C or D`)
      if os.all (· == .list) && bs.dropLast.any (fun b => alternatives b || closed b) && (bs.getLast?).any alternatives then unclear unclearComma
      -- (`A, B or C, D`, and `A and B or C, D`, which the forms of the grammar read)
      if os.all (· == .list) then
        if listInside .and bs.dropLast then unclear unclearInner
        if bs.any fun b => !linked b && (b.drop 1).any (·.op == .and) && (b.drop 1).any (·.op == .or) then unclear unclearMix
        -- (`A and B, C or D`, `A or B, C and D`. Not `A and B, that is, C or D`, where the first statements are said again, `Natural.restatedStep`)
        let word (b : List Run) : List Op := ((b.drop 1).takeWhile (!·.op.isLink)).map (·.op)
        let restated (b : List Run) : Bool := (b.getLast?).any fun r => (r.body.reverse.takeWhile (!·.isM)).any (·.key == [44])
        if bs.dropLast.any fun b => !restated b && (word b).any fun o => (word (bs.getLast?.getD [])).any (· != o) then unclear unclearMix
      -- (`A, B and C`: the last comma is missing. `A, or B, C or D`)
      let (os, bs) : List Op × List (List Run) :=
        match bs.getLast? with
        | some b => if b.length > 1 && !linked b && (os.all (· == .list) || (os.getLast? == some .list && (os ++ (b.drop 1).map (·.op)).all fun o => o == .list || o == .or)) then
            (os ++ (b.drop 1).map (·.op), bs.dropLast ++ singles b) else (os, bs)
        | none => (os, bs)
      -- (`$s=0$, $x\ge1$ or $x\le-1$ for all $x\in A$`: a list, and its last word stands under the range)
      let lastOp := ((bs.getLast?).bind (·.head?)).bind (·.lastOp)
      let (os, list) : List Op × Bool := match lastOp with
        | some o => if os.all (· == .list) && !(bs.dropLast.any fun b => b.any (·.closed)) then (os.dropLast ++ [o], true) else (os, os.contains .list)
        | none => (os, os.contains .list)
      -- (`A if B, C, and D, and E`, `A if and only if B, C or D, and E`: the first word ends the list, and `E` may go on with it or be a statement of its own. Without
      -- commas in the condition it is that, `A if B, and E`)
      if let some k := (if os.head? == some .list && linked (bs.head?.getD []) then
          (List.range os.length).find? fun k => os[k]? != some .list || (bs[k + 1]?).any (·.length > 1) else none) then
        if k + 1 < os.length && !((bs.drop 1).take (k + 1)).any linked then
          let more := os.drop (k + 1)
          unclear (if more.all (· == .or) then unclearElse else if more.all (· == .and) then unclearInner else if more.contains .or then unclearMix else unclearBehind)
      let kinds := (os.filter (· != .list)).eraseDups
      if kinds.length > 1 then unclear unclearMix
      -- (`A, B and C, or D`)
      if kinds.any (listInside · bs) then unclear unclearInner
      -- (`A, B implies C`, `$A$, $B\implies C$`)
      if impliedBehind os bs then unclear unclearBoth
      -- (`A, B if C`: two statements beside each other, and the condition is one of the second. `A, B, D if C`: of the last one, or of all?)
      if os.all (· == .list) then
        let last := bs.getLast?.getD []
        -- (`$f(0)=1$, $f(x)>0$ for $x\in A$`: the range is one of the second statement)
        if rs.all (fun r => r.fronts.isEmpty && r.group.isEmpty) && last.any (·.closed) && !(bs.dropLast.any fun b => b.any (·.closed)) && bs.all (·.length == 1) then
          return { joinAll .and (← bs.mapM sub) with hard := true }
        let j := ((List.range last.length).find? fun j => j > 0 && (last[j]?).any (·.op.isLink)).getD last.length
        let op := ((last[j]?).map (·.op)).getD .cond
        let words := ((last.take j).drop 1).map (·.op)
        -- (`A, B or C if D`: the list ends with `or`, and the condition is about all of it. `A if and only if B, C or D if E`: the list is the second side)
        if linked last && !words.isEmpty && words.all (· == .or) && !((bs.drop 1).dropLast).any linked then
          let first := bs.head?.getD []
          let more ← ((bs.drop 1).dropLast ++ singles (last.take j)).mapM inner
          if !linked first then
            if op != .cond && op != .unless then unclear (if op == .implies || op == .imply then unclearBoth else unclearOrLink)
            let g := link op (joinAll .or ((← inner first) :: more)) (← inner (last.drop j))
            return { g with hard := true }
          let k := ((List.range first.length).find? fun k => k > 0 && (first[k]?).any (·.op.isLink)).getD 0
          if (first[k]?).any (·.op == .iff) && k == 1 && first.length == 2 && (op == .cond || op == .unless) && (last.drop (j + 1)).all (!·.op.isLink) then
            let g := link .iff (← inner (first.take k)) (joinAll .or ((← inner (first.drop k)) :: more))
            return { link op g (← inner (last.drop j)) with hard := true }
          unclear unclearMany
        if !linked last || bs.dropLast.any linked then unread
        if bs.length > 2 || lastOp.isSome then unclear (if last.any (·.op == .iff) then unclearIff else unclearList)
        return { joinAll .and (← bs.mapM sub) with hard := true }
      -- (`A, or B, C`)
      let some o := isList os | if kinds == [.or] then unclear unclearInner else unread
      if list then
        let first := bs.head?.getD []
        let last := bs.getLast?.getD []
        if ((bs.drop 1).dropLast).any linked then unread
        if linked last then
          -- (`A, B, and C if D`)
          if linked first then unread
          let some j := ((List.range last.length).drop 1).find? fun j => (last[j]?).any (·.op.isLink) | unread
          let op := ((last[j]?).map (·.op)).getD .cond
          if !(o == .or && (op == .cond || op == .unless)) then unclear (if op == .iff then unclearIff else unclearList)
          let l ← (bs.dropLast ++ [last.take j]).mapM inner
          let g := link op (joinAll o l) (← inner (last.drop j))
          return { g with hard := true }
        if linked first then
          -- (`A if and only if B, C, and D`: the list is the second side)
          let some j := ((List.range first.length).drop 1).reverse.find? fun j => (first[j]?).any (·.op.isLink) | unread
          if (first.drop (j + 1)).length > 0 then unread
          let op := ((first[j]?).map (·.op)).getD .cond
          let r ← ((first.drop j) :: bs.drop 1).mapM inner
          let l := first.take j
          if l.length > 1 then unclear (if op == .iff then unclearIff else unclearCond)
          let g := link op (← inner l) (joinList o r)
          return { g with hard := true }
      -- (`A, or B if C`: the same in both groupings)
      let harmless (b : List Run) : Bool := (b.drop 1).all fun r => !r.op.isLink || r.op == .cond || r.op == .unless
      if o == .or && !(!bs.dropLast.any linked && (bs.getLast?).all harmless) then
        -- (`A if B, or C`: one more condition, or an alternative)
        if !(bs.getLast?).any linked && bs.dropLast.any (fun b => (b.drop 1).any fun r => r.op.isLink && r.op != .unless) then unclear unclearElse
        -- (`A, or B and C if and only if D`)
        if !(bs.getLast?).all harmless then unclear unclearEnd
        unread
      let gs ← bs.mapM sub
      let g := joinAll o gs
      -- (`Then A or B, C, or D.`: the forms of the grammar read two statements)
      return { g with hard := g.hard || bs.dropLast.any linked || bs.any fun b => b.length > 1 && !linked b && ((list && o == .or) || (b.drop 1).any (·.op != o)) }
    let links := ix.filter fun i => (at' i).op.isLink
    -- (`A if B and it is clear that C`: a statement of its own. `A if B and we have C`: that, or one more condition)
    if let some j := ix.find? fun j => (at' j).op == .and && !(at' j).comma && (at' j).stated && links.any fun i => i < j && (at' i).op != .implies && (at' i).op != .imply then
      if !(at' j).told then unclear unclearLinks
      return { joinAll .and [← sub (rs.take j), ← sub (rs.drop j)] with hard := true }
    if (links.find? fun i => (at' i).op != .implies && (at' i).op != .imply).any fun i => (rs.drop (i + 1)).any (·.drawn) then unclear unclearDrawn
    let joints (rs : List Run) : List Op := ((rs.drop 1).map (·.op)).eraseDups
    match links with
    | [] =>
      match joints rs with
      | [o] => return joinAll o (← rs.mapM fun r => inner [r])
      | _ => unclear unclearMix
    | [i] =>
      let l := rs.take i
      let r := rs.drop i
      let op := (at' i).op
      -- (`every ideal $M$ of $R$ is maximal if and only if $R/M$ is a field`: the second side speaks of the object of the phrase, which is about both)
      if meet (l.flatMap fun s => if s.done.isSome then [] else quantified e.settled s.body) (r.flatMap (·.names e)) then unread
      let js := joints l
      if js.length > 1 then unclear unclearMix
      if op == .imply then
        if js != [.and] then unread
        return link op (← inner l) (← inner r)
      let g ← if l.length == 1 then do pure (link op (← inner l) (← inner r))
        else match op, js with
          | .cond, [.or] | .unless, [.or] => do pure (link op (← inner l) (← inner r))
          | .iff, _ =>
            -- (`$|x|\ge0$ and $|x|=0$ if and only if $x=0$`: an inequality and its case of equality, two claims. Of other statements the words do not
            -- say whether the equivalence is about both)
            if pl != .inner && l.length == 2 && r.length == 1 && js == [.and] && !e.reworded && equalityPair (at' 0) (at' 1) then do
              pure (joinAll .and [← inner (l.take 1), link op (← inner (l.drop 1)) (← inner r)])
            else unclear (if js == [.or] then unclearOrLink else unclearIff)
          | .only, [.or] => unclear unclearOrLink
          | .only, _ => unclear unclearOnly
          | .implies, _ => unclear unclearBoth
          | _, _ => unclear unclearCond
      -- (`$a$ divides $b$ and $c$ if and only if …`: the whole statement is the first side)
      return { g with hard := g.hard || rs.length > 2 || (op != .cond && rs.any (·.joinsWords)) }
    | [i, j] =>
      if j == i + 1 && (at' i).op == .iff && (at' j).op == .cond && i == 1 then
        -- (`A if and only if B if C`; `$S$ is compact if and only if $S$ is closed, bounded and nonempty if $a>0$`: the forms of the grammar cut the list of the words)
        let g := link .cond (← inner (rs.take j)) (← inner (rs.drop j))
        return { g with hard := g.hard || rs.any (·.joinsWords) }
      -- (`A if and only if B or C if D`: a condition behind `or` is of both)
      if (at' i).op == .iff && (at' j).op == .cond && i == 1 && (List.range j).all fun k => k ≤ i || (at' k).op == .or then
        return { link .cond (← inner (rs.take j)) (← inner (rs.drop j)) with hard := true }
      if j == i + 1 && (at' i).op == .iff && (at' j).op == .iff then unclear unclearChain
      if (at' j).op == .implies || (at' j).op == .imply then
        -- (`A if and only if B implies C`: the implication is the second side. Not so in `A if B implies C`, where `A if B` can imply `C`)
        if i != 1 || (at' i).op != .iff then unclear unclearImplies
        let g := link (at' i).op (← inner (rs.take i)) (← inner (rs.drop i))
        return { g with hard := true }
      if (at' i).op == .implies || (at' i).op == .imply then
        -- (`A implies B if C`: the same in both groupings)
        if j == i + 1 && ((at' j).op == .cond || (at' j).op == .unless) then
          let g := link (at' j).op (← inner (rs.take j)) (← inner (rs.drop j))
          return { g with hard := true }
        unclear unclearImplies
      -- (`A if B and C if D`: two statements)
      let ks := (List.range j).filter (· > i)
      match ks with
      | [k] =>
        if (at' k).op != .and || i != 1 then unclear unclearMany
        if (at' i).op != (at' j).op then unclear unclearLinks
        let g := joinAll .and [← inner (rs.take k), ← inner (rs.drop k)]
        return { g with hard := true }
      | _ => unclear unclearMany
    | _ => unclear unclearMany

end

/-! ### Conditions inside other sentences -/

/-- The statements of the condition `is` of another sentence (`A real number $x$ is called good if A and B, or C.`), as one clause. -/
def condition (e : Env) (is : Items) : R Got := do
  let e := { e with hyp := true }
  let fuel := 6 * is.length + 60
  eval fuel e .inner (← settle e (← runs fuel e .and false is))

/-- The findings about `and`, `or` and commas between statements. -/
def mixFindings : List Codes := [unclearMix, unclearInner, unclearComma]

/-- The finding about a condition in which `and` and `or` join statements without a comma between them. -/
def mixed (e : Env) (is : Items) : Option Codes :=
  if !has [w!"and"] is || !has [w!"or"] is then none else
  match condition { e with skeleton := true } is with
  | .error (.unclear msg) => if mixFindings.contains msg then some msg else none
  | _ => none

/-- The finding about a list beside another word in the condition of new letters, `Let $x$ be a real number such that $A$, $B$ or $C$, and $D$.`: the forms of the
grammar group it in their own way. Not behind a phrase in front (`For all $x$ with $A$, $B$ or $C$, $D$ and $E$.`), where a comma may end the condition. -/
def listedInside (e : Env) (is : Items) : Option Codes :=
  let is := is.dropWhile (·.isIn [[44], w!"then", w!"hence", w!"thus", w!"so", w!"now", w!"and", w!"moreover", w!"also", w!"finally", w!"therefore"])
  if !has [w!"or"] is || !has [[44]] is || is.head?.any (·.isIn [w!"for", w!"every", w!"each", w!"all", w!"any", w!"if", w!"when", w!"whenever", w!"given", w!"no", w!"there",
      w!"some", w!"unless"]) then none else
  (List.range is.length).findSome? fun i => do
    let r ← after conditionLinks (is.drop i)
    let here := (opening r).takeWhile fun x => !x.isIn [[59], [58], w!"then", w!"we", w!"let", w!"such"]
    let here := (here.reverse.dropWhile (·.isIn [[44], w!"and"])).reverse
    if !startsStatement here then none else
    match condition { e.with (lettersIn (is.take i)) with skeleton := true } here with
    | .error (.unclear msg) => if msg == unclearInner || msg == unclearComma then some msg else none
    | _ => none

/-- Whether the forms of the grammar take a comma of the condition `is` of a notion for `and` where it is none: `A or B, C, or D`, `either A, B or C, and D`. (`g`: its reading.) -/
def besideList (g : Got) (is : Items) : Bool := g.hard && has [[44]] is && (has [w!"either"] is || match g.clause with | .orC .. => true | _ => false)

/-- The finding about a condition at the end of the condition of another sentence, `$a>0$ and $a<c$ for $c>0$` about a `c` in force: one of the last
statement alone, or of both. -/
def ended (e : Env) (is : Items) : Option Codes :=
  if !has [w!"and"] is || !has [w!"for"] is then none else
  match condition { e with skeleton := true } is with
  | .error (.unclear msg) => if msg == unclearCond then some msg else none
  | _ => none

/-- The finding about an implication behind another statement in the condition of new letters, `Let $x$ be a real number such that $A$ and $B$ implies $C$.`,
`… such that $A$, $B$ implies $C$.`: nothing but the condition stands behind `such that`. -/
def impliedInside (e : Env) (is : Items) : Option Codes :=
  let arrow (i : Item) : Bool := match i with | .mt ts => ts.any fun p => arrowWords p.tok == some [w!"implies"] | _ => false
  if !is.head?.any (·.isIn [w!"let", w!"suppose", w!"assume"]) || !is.any fun i => i.isIn [w!"implies", w!"imply"] || arrow i then none else
  (List.range is.length).findSome? fun i => do
    let r ← after conditionLinks (is.drop i)
    let here := (opening r).takeWhile fun x => !x.isIn [[59], [58], w!"then", w!"we", w!"let", w!"such"]
    let here := (here.reverse.dropWhile (·.isIn [[44], w!"and"])).reverse
    if !startsStatement here then none else
    match condition { e.with (lettersIn (is.take i)) with skeleton := true } here with
    | .error (.unclear msg) => if msg == unclearBoth then some msg else none
    | _ => none

/-- The finding about a condition inside a sentence of which a display holds the last statements, where the words group them in another way: `such that $x>0$ and
\[x<1,\text{ or }x=-2.\]`. -/
def displayedInside (links : List (List Codes)) (e : Env) (is : Items) : Option Codes :=
  if e.together.isEmpty then none else
  (List.range is.length).findSome? fun i => do
    let r ← after links (is.drop i)
    let here := (opening r).takeWhile fun x => !x.isIn [[59], [58], w!"then", w!"we", w!"let", w!"such"]
    let here := (here.reverse.dropWhile (·.isIn [[44], w!"and"])).reverse
    if !startsStatement here then none else
    match condition { e.with (lettersIn (is.take i)) with skeleton := true } here with
    | .error (.unclear msg) => if msg == unclearDisplay then some msg else none
    | _ => none

/-- The finding about an alternative behind a range with a condition of its own, in the condition of another sentence, `For every function $f$ with $f(x)>0$ for all $x\in\mathbb{R}$ with $x>1$ or
$f(0)=1$, we have …`: the forms of the grammar take it for one of the condition of the range. -/
def elseInside (links : List (List Codes)) (e : Env) (is : Items) : Option Codes :=
  if !has [w!"or"] is || !has [w!"for"] is then none else
  (List.range is.length).findSome? fun i => do
    let r ← after links (is.drop i)
    let here := (opening r).takeWhile fun x => !x.isIn [[44], [59], [58], w!"then", w!"we", w!"let", w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided",
      w!"implies", w!"imply"]
    if !has [w!"or"] here || !has [w!"for"] here || !startsStatement here then none else
    match condition { e.with (lettersIn (is.take i)) with skeleton := true } here with
    | .error (.unclear msg) => if msg == unclearRangeOr || msg == unclearRangeElse then some msg else none
    | _ => none

/-- The finding about a condition inside a sentence (`mixed`, `ended`, `impliedInside`, `listedInside`, `displayedInside`, `elseInside`): what stands behind one of the `links`, up to the
next comma or link. -/
def mixedInside (links : List (List Codes)) (e : Env) (is : Items) : Option Codes :=
  (impliedInside e is).orElse fun _ => (listedInside e is).orElse fun _ => (displayedInside links e is).orElse fun _ => (elseInside links e is).orElse fun _ =>
  if !has [w!"and"] is || !has [w!"or", w!"for"] is then none else
  (List.range is.length).findSome? fun i => do
    let r ← after links (is.drop i)
    let here := (opening r).takeWhile fun x => !x.isIn [[44], [59], [58], w!"then", w!"we", w!"let", w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided",
      w!"implies", w!"imply", w!"such"]
    -- (the index of `a sequence $(a_n)$ such that $a_0=1$ and $a_{n+1}=2a_n$ for $n\ge0$` is not in force)
    let named := (is.take i).flatMap fun x => match x with | .mt ts => Natural.headLetters ts | _ => []
    if startsStatement here then (mixed (e.with (lettersIn (is.take i))) here).orElse fun _ => ended (e.with named) here else none

/-- Whether the forms of the grammar group the statements of the condition of a notion so (`c`: with `Env.skeleton`): each part between two `and` is one
statement, or alternatives that are one statement each. -/
def flatGroups : Nat → Clause → Bool
  | 0, _ => false
  | f + 1, c => (conjuncts 40 c).all fun c => (disjuncts 40 c).all fun d => match d with
    | .both _ | .orC .. => false
    | .iffC p q | .ifClause p q => flatGroups f p && flatGroups f q
    | .noneExist c | .under _ c | .thereIs _ c | .ifThen _ c | .aliased _ c | .existsNP _ _ (some c) | .infinitelyMany _ (some c)
    | .countSuch _ _ _ (some c) => flatGroups f c
    | .existsNPs _ cs => cs.all (flatGroups f)
    | _ => true

/-- A sentence that may define a notion, cut behind the word before its condition: `A real number $x$ is called good if`, and `$x>0$ and $x<1$, or
$x=-2$`. -/
def notionCut (is : Items) : Option (Items × Items) := do
  let start := ((is.findIdx? (·.isIn [w!"called", w!"call", w!"say", w!"said"])).map (· + 1)).getD 1
  let links := Natural.iffWords ++ Natural.conditionWords
  let i ← (List.range is.length).find? fun i => i ≥ start && (after links (is.drop i)).any startsStatement
  let r ← after links (is.drop i)
  some (is.take (is.length - r.length), r)

/-- The words between the object of `By a NAME we mean a NP $x$ such that A.` and its condition (`Grammar.rels`). -/
def nounLinks : List (List Codes) := conditionLinks ++ [ph!"so that", ph!"having", ph!"that satisfies", ph!"which satisfies", ph!"where"]

/-- A definition of a noun, cut behind the word before its condition: `By a good number we mean a real number $x$ such that`, and `$x>0$ and $x<1$, or $x=-2$`. -/
def nounCut (is : Items) : Option (Items × Items) := do
  let i ← (List.range is.length).find? fun i => i > 0 && (after nounLinks (is.drop i)).any startsStatement
  let r ← after nounLinks (is.drop i)
  some (is.take (is.length - r.length), r)

/-- A sentence that names a notion behind its condition, cut around the condition: `If`, `$x>0$ and $x<1$, or $x=-2$`, and `, then a real number $x$ is called good`. -/
def frontCut (is : Items) : Option (Items × Items × Items) := do
  let lead := (is.takeWhile (·.isIn [w!"then", w!"moreover", w!"furthermore", w!"finally", w!"similarly", w!"now", w!"also", w!"next", [44]])).length
  let r ← after [ph!"if", ph!"when", ph!"whenever"] (is.drop lead)
  let v ← r.findIdx? (·.isIn [w!"called", w!"call", w!"say", w!"said"])
  let c ← (List.range v).reverse.find? fun i => (r[i]?).any (·.key == [44])
  if c == 0 || !startsStatement r then none
  some (is.take (is.length - r.length), r.take c, r.drop c)

/-- The ways to cut a definition around its condition: the words before it, the condition, and the words behind it. -/
def notionCuts (is : Items) : List (Items × Items × Items) :=
  ((notionCut is).map fun (a, c) => (a, c, [])).toList ++ (frontCut is).toList ++ ((nounCut is).map fun (a, c) => (a, c, [])).toList

/-- The definition of a notion with the clause `c` in place of the mark (`markItem`) that stands for its condition. -/
def plugNotion (c : Clause) (sn : Sent) : Option Sent :=
  let cond (k : NotionCond) : Option NotionCond := match k with
    | .formula φ bs => if isMark (.fact φ) then some (.clause (bs.foldr Clause.under c)) else none
    | .clause x => (plug c 8 x).map NotionCond.clause
    | _ => none
  match sn with
  | .defNotion subj name abbr k noun => (cond k).map fun k => .defNotion subj name abbr k noun
  | .defRelNotion subj name prep obj k noun more => (cond k).map fun k => .defRelNotion subj name prep obj k noun more
  | .defVerb subj words base obj k => (cond k).map fun k => .defVerb subj words base obj k
  | _ => none

/-- The tokens of a sentence with those of the condition in place of the mark. -/
def unmark (cond : List PTok) : Nat → List PTok → List PTok
  | 0, ts => ts
  | f + 1, ts =>
    let mark := (flat [markItem 0]).map (·.tok)
    if (ts.take mark.length).map (·.tok) == mark then cond ++ ts.drop mark.length else match ts with
      | t :: r => t :: unmark cond f r
      | [] => []

/-! ### The sentence -/

/-- What is in force where a sentence is read (see `read`). -/
def envOf (parse : List PTok → Option Sent) (vars names constants : List Codes) (pos : Nat) (reworded : Bool := false) (together : List (Nat × Nat) := [])
    (ofResult given loose : List Codes := []) : Env :=
  { parse := fun is => parse (flat is ++ [period pos]), known := given ++ vars ++ names ++ constants, vars := given ++ vars, constants, reworded, together,
    ofResult, loose, own := given }

/-- `Let $f$ be a function such that $f(x)>0$ whenever $x>0$ and $f(0)=0$.`, `$f$ is called tame if $f(x)>0$ whenever $x>0$ and $f(0)=0$`: the statement behind `and` names none of the
letters that the condition introduces and is about the function of the first one, so that it is a statement of its own, as behind `Suppose that` (`apartFrom`, `listBehind`). The forms of the
grammar take it for a part of the condition; they read it rightly with a comma before `and`. Only for what a sentence assumes: not in a claim, nor behind `there is`. `known`: the letters in
force; `defining`: whether it stands in a definition. -/
def withStatementsApart (known : List Codes) (defining : Bool) (toks : List PTok) : Except Codes (List PTok) :=
  let body := sentenceBody toks
  let named : Bool := has [w!"called", w!"call", w!"say", w!"said"] (items body) ||
    (defining && !(items body).head?.any (·.isIn [w!"then", w!"hence", w!"thus", w!"so", w!"therefore", w!"clearly", w!"note", w!"observe", w!"recall", w!"indeed"]))
  let links : List (List Codes) := conditionLinks ++ [ph!"so that", ph!"having", ph!"satisfies", ph!"satisfy"] ++ if named then Natural.iffWords ++ [ph!"if", ph!"when", ph!"whenever"] else []
  -- (the part of the sentence that is assumed)
  let assumed (is : Items) : Nat :=
    let first := (is.take 5).findIdx? (·.isIn [w!"let", w!"suppose", w!"assume", w!"if", w!"when", w!"whenever"])
    let byIf : Bool := first.any fun i => (is[i]?).any (·.isIn [w!"if", w!"when", w!"whenever"])
    if byIf then
      (is.findIdx? (·.key == w!"then")).getD (((List.range is.length).find? fun i => (is[i]?).any (·.key == [44]) && (is[i + 1]?).any (·.isIn [w!"we", w!"there", w!"it"])).getD 0)
    else if first.isSome || named then is.length else 0
  let step (is : Items) : Except Codes (Option Items) :=
    let front := is.take (assumed is)
    let at' (k : Nat) : Option (Except Codes Items) := do
      let r ← after conditionWords (front.drop k)
      let l ← (List.range k).reverse.find? fun l => (after links (front.drop l)).any fun x => x.length > front.length - k && startsStatement x
      let x ← after links (front.drop l)
      let before := front.take l
      if has [w!"there", w!"no"] before || ((front.take k).drop l).any (·.isIn [w!"then", w!"there", w!"we"]) then none
      let clause := (front.take k).drop (front.length - x.length)
      let cur := (clause.reverse.takeWhile fun i => !i.isIn [[44], w!"and", w!"that"]).reverse
      let h := r.takeWhile fun i => !i.isIn [[44], [59], w!"if", w!"iff", w!"whenever", w!"when", w!"unless", w!"provided", w!"then", w!"only", w!"precisely", w!"exactly"]
      let behind := r.drop h.length
      -- (`… whenever $x\ge0$ and $f(x)=0$ for all $x<0$` is read as it stands)
      if !startsClause cur || has [w!"for"] h then none
      let p := posOf r
      let e := { envOf (fun _ => none) (lettersIn before ++ known) [] [] p with hyp := true }
      let fuel := 6 * is.length + 60
      let start := front.length - r.length
      match apartFrom fuel e cur h behind with
      | .error (.unclear msg) => some (.error msg)
      | .error .unread => none
      | .ok (some i) => some (.ok (is.take (start + i) ++ say (posOf (is.drop (start + i))) [[44]] ++ is.drop (start + i)))
      | .ok none => match listBehind fuel e cur h behind with
        | .error (.unclear msg) => some (.error msg)
        -- (`…, $f(0)=0$ and $f(-1)=2$` as `…, and $f(0)=0$ and $f(-1)=2$`; a list that goes on with the condition of a definition, `… is called good if $f(x)>0$ whenever $x>0$,
        -- $x\ne1$ and $x\ne2$`, as `… whenever $x>0$ and $x\ne1$ and $x\ne2$`: the forms of the grammar take it for further parts of the definition)
        | .ok (some (j, more)) =>
          if more && !named then none else
          let list := behind.take j
          let q := posOf behind
          let word : List Codes := if has [w!"or"] list then ph!"or" else ph!"and"
          let joined := list.zipIdx.flatMap fun (i, n) =>
            if i.key != [44] then [i] else if (list[n + 1]?).any (·.isIn [w!"and", w!"or"]) then [] else say q word
          some (.ok (is.take (start + h.length) ++ (if more then [] else say q [[44]]) ++ joined ++ is.drop (start + h.length + j)))
        | _ => none
    match (List.range front.length).findSome? at' with
    | some (.ok is') => .ok (some is')
    | some (.error msg) => .error msg
    | none => .ok none
  let rec go : Nat → Items → Except Codes Items
    | 0, is => .ok is
    | f + 1, is => match step is with
      | .ok (some is') => go f is'
      | .ok none => .ok is
      | .error msg => .error msg
  if !(items body).any (·.isIn [w!"if", w!"when", w!"whenever", w!"provided", w!"assuming", w!"as", w!"once"]) || !has [w!"and"] (items body) then .ok toks else
  match go 3 (items body) with
  | .ok is => .ok (if is == items body then toks else flat is ++ toks.drop body.length)
  | .error msg => .error msg

/-- `Suppose that S`, `We assume further that S`: what the words before `S` say of the assumptions, and `S`. -/
def assumption (e : Env) (is : Items) : Option ((List Clause → Sent) × Items) := do
  let words : List Codes := [w!"suppose", w!"assume", w!"we", w!"let", w!"us", w!"now", w!"that", w!"further", w!"furthermore", w!"moreover", w!"also",
    w!"in", w!"addition", w!"additionally", w!"next", w!"instead", w!"conversely", w!"for", w!"a", w!"the", w!"contradiction", w!"contrary", w!"to",
    w!"finally", w!"again", w!"first", w!"then", [44]]
  let head := is.takeWhile (·.isIn words)
  if !has [w!"suppose", w!"assume"] head then none
  let k ← match head.findIdx? (·.key == w!"that") with
    | some k => some (k + 1)
    | none => (head.findIdx? (·.isIn [w!"suppose", w!"assume"])).map (· + 1)
  match e.parse (is.take k ++ [markItem (posOf is)]) with
  | some (.suppose [h] additive caseLike contra _) =>
    if isMark h then some (fun hs => .suppose hs additive caseLike contra none, is.drop k) else none
  | _ => none

/-- The statements of `if $A$, then $B_1$ and $B_2$` one by one, each with the condition: as many claims as the forms of the grammar make of the words. -/
def oneByOne : Nat → Clause → Clause
  | 0, c => c
  | f + 1, c => match c with
    | .under b k => .under b (oneByOne f k)
    | .both ks => .both (ks.map (oneByOne f))
    | .ifClause h (.both ks) => .both (ks.map (.ifClause h))
    | c => c

/-- The claims of a clause: its binders in front, then what `and` joins, each with the hypotheses of all. -/
def claimsOf (c : Clause) : Sent :=
  let rec binders : Nat → Clause → List Bind × Clause
    | 0, c => ([], c)
    | f + 1, c => match c with
      | .under b c => let (bs, c) := binders f c; (b :: bs, c)
      | c => ([], c)
  let (bs, c) := binders 8 c
  let (hs, c) := peelIf 8 c
  let cs := (conjuncts 8 c).map fun c => hs.foldr Clause.ifClause c
  -- (a hypothesis of the first claim alone: `A if C, and B`)
  let own (c : Clause) : Bool := match c with | .ifClause .. | .ifThen .. => true | _ => false
  let cs := match cs with
    | c :: rest => if own c && rest.head?.any (!own ·) then Clause.both [c] :: rest else cs
    | [] => []
  .claims .none bs (cs.map fun c => ⟨[], c, [], [], []⟩)

/-- The reading of a sentence made of several statements. `hard`: `Grammar.parseSentence` may group its words in another way. `free`: it
names a letter that nothing has introduced and that the sentence does not bind. -/
structure Reading where
  hard : Bool
  free : Bool
  sent : Sent
  /-- What a reason in front of the statement claims, where it is no part of `sent`. -/
  reason : Option Sent := none

/-- Whether the range behind `, with` is about a letter that the condition in front introduces, where that condition is read by the forms of the grammar alone:
`If $v$ is positive, then $A$, with $B$ for $v\ge\frac12$` (`withBehindIf`). -/
def rangeBehindIf (e : Env) (is : Items) : Bool := match condFront is with
  | .ok (some (false, h, t)) => match cutLast [ph!", with"] t with
    | some (_, _, b) => !has [[44], [59]] b && meet ((Natural.sayings (Natural.ownTail b)).map (·.1)) ((lettersIn h).filter (!e.known.contains ·))
    | none => false
  | _ => false

def unclearParted : Codes :=
  w!"the range behind the comma introduces a letter again that is in force, and the condition in front of it names this letter: the words do not say whether the range is one of the condition or of the whole sentence. Write it in the condition without a comma (If $f(x)>0$ for all $x>1$, then …), or in front of the sentence (For all $x>1$, if …)"

/-- Whether the range behind a comma in a condition introduces a letter in force again that the condition names: `If $f(x)>0$, for all $x>1$, then $f(2)>0$.` after `Let $x$ be a real
number.`, and `$f(2)>0$ if $f(x)>0$, for all $x>1$`, where the statement in front does not name it. The forms of the grammar take it for a range of the whole sentence, and that of
`Since $f(x)>0$, for all $x>1$, we have $f(2)>0$.` for one of the claim alone. `grouped`: the statements are read here, with the range in the condition, and so do the forms behind
`whenever` and `if and only if`. -/
def rangeParted (e : Env) (is : Items) (grouped : Bool := false) : Bool :=
  let ranged (front h : Items) : Bool := (commaRanges h).any fun (a, q) =>
    (Natural.phraseLetters q).any fun v => e.vars.contains v && (lettersIn a).contains v && !(lettersIn front).contains v
  if is.head?.any (·.isIn [w!"since", w!"because", w!"as"]) then (commaRanges is).any fun (a, q) =>
    !has [[44]] a && (is[a.length + 1 + q.length]?).any (·.key == [44]) && (Natural.phraseLetters q).any fun v => e.vars.contains v && (lettersIn a).contains v else
  match condFront is with
  | .ok (some (_, h, _)) => ranged [] h
  | _ => match cut conditionWords is with
    | some (a, w, h) => !a.isEmpty && ranged a h && !(grouped && ([ph!"whenever", ph!"when"].contains w || starts ph!"and only if" h))
    | none => false

/-- Whether the range at the end is one of a reason alone, `$G$ is abelian, since $xy=yx$ for all $x,y\in G$`: the statement in front of the reason does not name its letters. The small steps make
two statements of such a sentence, `$xy=yx$ for all $x,y\in G$` and `$G$ is abelian`. `known`: the letters in force. -/
def rangedReason (known : List Codes) (is : Items) : Bool :=
  let opens (k : Nat) : Bool := match is.drop k with
    | w :: r => w.isIn [w!"since", w!"because"] || (w.key == w!"as" && (is[k - 1]?).any (·.key == [44]) && Natural.asReason r)
    | [] => false
  match (List.range is.length).reverse.find? fun k => k > 0 && opens k with
  | none => false
  | some k => match cutLast [ph!"for", ph!"whenever", ph!"when", ph!"if"] (is.drop (k + 1)) with
    | some (b, _, q) =>
      let new := (Natural.phraseLetters q ++ q.flatMap fun i => match i with | .mt ts => Natural.headLetters ts | _ => []).filter (!known.contains ·)
      !new.isEmpty && !has [[44]] q && !new.any (lettersIn (is.take k)).contains && new.any (lettersIn b).contains
    | none => false

/-- The sentence without the commas in front of `for all`, `for every`, `for each` and `for any`: `$A$ if and only if $B$ for all $x>1$`. -/
def joinRanges (is : Items) : Items :=
  (is.zipIdx.filter fun (x : Item × Nat) => !(x.1.key == [44] && (is[x.2 + 1]?).any (·.key == w!"for") &&
    (is[x.2 + 2]?).any (·.isIn [w!"all", w!"every", w!"each", w!"any"]))).map (·.1)

/-- Whether several equations about the terms of one sequence stand behind `defined by` or `given by`: `The sequence $(F_n)_{n\ge0}$ is defined by $F_0=0$, $F_1=1$ and
$F_{n+2}=F_{n+1}+F_n$ for $n\ge0$.` They are the values of one object, and no statements of their own. -/
def valuesBehindBy (is : Items) : Bool :=
  let base (x : Item) : Option Tok := match x with
    | .mt ts => if ![[Tok.msym 61], [Tok.cmd w!"coloneqq"]].contains (relsOf ts) then none else match bodyOf ts with
      | a :: u :: _ => if u.tok == .msym 95 then some a.tok else none
      | _ => none
    | _ => none
  (List.range is.length).any fun k => match is.drop k with
    | v :: b :: r => v.isIn [w!"defined", w!"given", w!"recursively"] && b.key == w!"by" &&
      match ((r.takeWhile fun x => x.isM || x.isIn [[44], w!"and"]).filter (·.isM)).map base with
      | some a :: more => !more.isEmpty && more.all (· == some a)
      | _ => false
    | _ => false

/-- `$n^2$ is even if $n$ is even, and odd if $n$ is odd, and $B$` (`Flex.casesForm`) with the subject in front of its second predicate, `…, and $n^2$ is odd if $n$ is odd, and $B$`: `B` is a statement
of its own there, as behind any other condition. `none`: nothing stands behind the second condition, or a list. An error is the finding about `…, or $B$`. In `$S$ is compact if $S$ is closed and bounded
whenever $a>0$` the word behind `and` is one of the first condition: the sentence stays as it is. -/
def casesApart (is : Items) : Option (Except Codes Items) := do
  let ifs (i : Item) : Bool := i.isIn [w!"if", w!"iff", w!"when", w!"whenever"]
  let ts := Flex.iffWord (flat is)
  let (front, ts) ← if (Flex.casesForm ts).isSome then some ([], ts) else Flex.ifFront ts
  let (range, ts) := Flex.binderFront ts
  let b := items ts
  let v ← b.findIdx? (·.isIn [w!"is", w!"are", w!"has"])
  let i ← b.findIdx? ifs
  let r := b.drop (i + 1)
  let k ← r.findIdx? ifs
  let j ← (List.range k).reverse.find? fun j => (r[j]?).any (·.key == w!"and")
  let comma := j > 0 && (r[j - 1]?).any (·.key == [44])
  let cond := r.take (if comma then j - 1 else j)
  let toks (is : Items) : List Tok := (flat is).map (·.tok)
  let same : Bool := (b[i]?).map (·.key) == (r[k]?).map (·.key)
  let own : Bool := toks (cond.take v) == toks (b.take v)
  -- (`$n^2$ is even whenever $n$ is even and odd if $n$ is odd`: both conditions are about one object)
  let about (is : Items) : List Tok := toks (is.takeWhile (!·.isIn [w!"is", w!"are", w!"has"]))
  let parallel : Bool := about cond == about (r.drop (k + 1)) && (same || !own)
  let described : Bool := (cond.getLast?).any (!·.isM) && !parallel && (!same || own)
  if !comma && described then some (.ok is) else
  let behind := r.drop (k + 1)
  let c ← behind.findIdx? (·.key == [44])
  let w ← behind[c + 1]?
  if w.key == w!"or" then some (.error unclearElse) else
  if !w.isIn [w!"and", w!"but", w!"while", w!"whereas"] then none else
  let second := (r.take k).drop (j + 1)
  let second := if second.head?.any (·.isIn [w!"is", w!"are", w!"has"]) then b.take v ++ second else b.take (v + 1) ++ second
  let p := posOf (r.drop j)
  some (.ok (items (front ++ range) ++ b.take (i + 1) ++ cond ++ say p ph!", and" ++ second ++ r.drop k))

/-- Whether a reason stands behind a condition with no statement between them, `For every $x$ we have $A$ if $B$, since $C$`, `If $B$, since $C$, then $A$`: it is no part of
the condition, and the small steps put it where it belongs. -/
def reasonOfCondition (is : Items) : Bool :=
  let why : List Codes := [w!"since", w!"because"]
  let conds : List Codes := [w!"if", w!"iff", w!"when", w!"whenever", w!"provided", w!"unless", w!"assuming"]
  if !has why is || !has conds is then false else
  let (p, b) := Natural.front 4 is
  has why p || (List.range b.length).any fun k => (b[k]?).any (·.isIn why) &&
    (let c := (b.take k).reverse.takeWhile fun i => !i.isIn conds
     c.length < k && !has [w!"then", [59]] c)

/-- The reading of a sentence made of several statements (`none`: it is not one, or it is not read here). `vars`: the letters in force; `names`: the
names of the article; `constants`: the letters among them that are numbers, `\pi`. `reworded`: the sentence is not the author's but one that small steps made of it, and
`A and B if and only if C` gets no reading (the author's sentence may say it of one statement, `$a$ divides both $b$ and $c$ if and only if $C$`). An
error is the finding about its grouping, with whether each of its statements is read. `together`: the displays whose words join statements, which stand
in the line here. `ofResult`: the letters that the result has introduced before; `given`: those that a part of the author's sentence in front of this
one has introduced; `loose`: `Env.loose`; `ofText`: the letters of the running text that the result has not used; `indices`, `domains`: those of `Env`;
`strange`: the letters that a sentence introduces which is not read. `anewOfText`: a letter of `ofText` that a phrase of the sentence introduces is not in force. -/
def readWith (anewOfText : Bool) (parse : List PTok → Option Sent) (vars names constants : List Codes) (toks : List PTok) (reworded : Bool) (together : List (Nat × Nat))
    (ofResult given loose ofText indices : List Codes) (domains : List (Codes × MT)) (strange : List Codes) : Option (Except (Codes × Bool) Reading) :=
  let is := items (sentenceBody (punctuationOut toks))
  let is := match is.getLast? with | some i => if i.key == [44] then is.dropLast else is | none => is
  let pos := posOf is
  -- (`Then $a_n>0$ and $a_n\le1$ for all $n\ge1$.` after `Let $a_n=\frac1n$ for $n\ge1$.`: the range introduces `n`, and nothing has said of it before that it is an object)
  let anew := indices.filter (Natural.phraseLetters is).contains
  let less (ls : List Codes) : List Codes := if anew.isEmpty then ls else ls.filter (!anew.contains ·)
  let ofText := less ofText
  -- (`If $a<b$ and $f(x)\ge0$ for all $x\in[a,b]$, …` after `Let $x$ be a real number.` in the running text: the range introduces an `x` of its own)
  let own := if anewOfText then ofText.filter (Natural.phraseLetters is).contains else []
  let e := { envOf parse ((less vars).filter (!own.contains ·)) names constants pos reworded together (less ofResult) given (less loose) with indices := less indices, domains, unread := strange }
  let joined := has (w!"such" :: enders.filter fun w => ![w!"as", w!"so", w!"given", w!"in", w!"just"].contains w) is
  -- (`Since $f(x)>0$, for all $x>1$, we have $f(2)>0$.`)
  let sinceParted : Bool := is.head?.any (·.isIn [w!"since", w!"because", w!"as"]) && rangeParted e is
  -- (where the words do not say what the reason is about, that is the finding: `Natural.reasonOutside`)
  let because : Bool := reasonOfCondition is && (reworded || match Natural.reasonOutside vars toks with | .error _ => false | .ok _ => true)
  if is.length > 200 || !(joined || sinceParted || has [w!"suppose", w!"assume"] (is.take 4)) || because || rangedReason (vars ++ names) is ||
      is.head?.any (·.isIn [w!"let", w!"define", w!"denote", w!"write", w!"set", w!"put", w!"fix", w!"call"]) ||
      has [w!"called", w!"say", w!"said", w!"call", w!"denote", w!"denotes", w!"means", w!"write", w!"equality", [59]] is ||
      toks.any (·.tok == .cmd w!"coloneqq") || valuesBehindBy is then none else
  let fuel := 6 * is.length + 60
  let compound (rs : List Run) : Bool := match rs with
    | [r] => !r.fronts.isEmpty || r.tail.isSome || r.done.isSome
    | _ => true
  let got (pl : Place) (is : Items) (e : Env) : R Got := do
    -- (`Suppose that $x$ is a real number such that $x>0$ and $x<1$, or $x=-2$.`)
    if let some (a, c) := (if pl == .hyp then beSuch is else none) then
      if saysWhich e.known a c then (if e.lenient then unread else unclear unclearOr)
      let both : R Got := do
        let g ← condition e a
        let h ← condition (e.with (g.names.filter (!e.known.contains ·))) c
        return { clause := .both [g.clause, h.clause], names := (g.names ++ h.names).eraseDups, hard := true }
      return ← match both with
        | .error .unread => if e.lenient then unread else unclear unclearSuch
        | r => r
    let e := { e with hyp := pl == .hyp }
    let rs ← settle e (← runs fuel { e with start := pl == .claim } .and false is)
    if !compound rs && pl == .claim then unread
    if !e.lenient then if let some x := textTakenAgain e ofText rs then unclear (unclearAgain x)
    let g ← eval fuel e pl rs
    -- (`$A$, with $B$ for $C$`: the forms of the grammar put the range before both statements)
    let own : Bool := rs.any (·.going) && rs.any fun r => r.tail.isSome || r.op.isLink || r.op == .or
    -- (`exactly one of $A$ and $B$ holds, or $C$`: the forms take what stands behind the verb for one more part of the list)
    let counted : Bool := rs.length > 1 && rs.any fun r => (Natural.countedList r.body).isSome
    -- (`For every integer $n$, if $A$, then $B$ and $C$, and if $D$, then $E$`: the forms take `A` for a condition of `B` alone, or of `E` too)
    -- (not `If $a>2$, then $A$, but if $a<0$, then $B$`, where the first condition introduces its letter: two statements, each with its own `a`)
    let ifs (r : Run) : Bool := r.fronts.any (·.kind == .cond)
    let twice : Bool := match rs.dropWhile (!ifs ·) with
      | r :: more => more.any ifs && (r.fronts.filter (·.kind == .cond)).all (·.own.isEmpty)
      | [] => false
    -- (the claims are those of the forms: one for each statement behind a condition)
    let led := (rs.head?.map fun r => (r.fronts.filter (·.kind != .cond)).flatMap (·.own)).getD []
    let below : Bool := rs.any fun s => s.comma && s.op == .and && s.fronts.any fun u => u.kind == .cond && meet u.names led
    let g := if twice && below && pl == .claim then { g with clause := oneByOne 16 g.clause } else g
    return if own || counted || twice || rs.any (·.goesOn) || (takenAgain e rs true).isSome then { g with hard := true } else g
  let finding (pl : Place) (is : Items) (msg : Codes) : Option (Except (Codes × Bool) Reading) :=
    some (.error (msg, match got pl is { e with lenient := true } with | .ok _ => true | .error _ => false))
  -- (`$A$ if and only if $B$, for all $x>1$`: the words are read where the range has no comma in front of it)
  let parted (is : Items) : Option (Except (Codes × Bool) Reading) := match finding .claim is unclearParted with
    | some (.error (msg, false)) => finding .claim (joinRanges is) msg
    | r => r
  let run (pl : Place) (mk : Clause → Sent) (is : Items) : Option (Except (Codes × Bool) Reading) :=
    match got pl is e with
    | .ok g =>
      let free := g.names.any (!e.known.contains ·)
      -- (`Suppose that $x=1$, $x=2$, or $x=3$.` introduces `x`: the forms of the grammar do not look at the commas)
      some (.ok { hard := g.hard || (pl == .hyp && free && has [w!"or"] is && has [[44]] is), free, sent := mk g.clause })
    | .error (.unclear msg) => finding pl is msg
    | .error .unread => none
  -- (words that join statements in another way than `and` does)
  let links : List Codes := [w!"or", w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"implies", w!"imply", w!"assuming", w!"once"]
  match assumption e is with
  -- (`Suppose that $x>1$ and hence $x>0$, or $x<-1$.`, `Suppose that $x>1$ if $n>3$, so $x>0$.`)
  -- (`Suppose that $x>1$, so $x>0$.`: a claim behind the assumption, read as a sentence of its own)
  | some (mk, s) => if draws s then
      (if has links s then finding .hyp s unclearDrawn else
        match (do return takenAgain e (← runs fuel e .and false s) : R (Option (Codes × Bool))) with
        | .ok (some x) => finding .hyp s (unclearAgain x)
        | _ => none) else run .hyp (fun c => mk (conjuncts 8 c)) s
  | none =>
    let lead (is : Items) : Items := ((after [ph!"then"] is).map dropComma <|> afterOpening is).getD is
    let is := lead (lead is)
    -- (`$n^2$ is even if $n$ is even, and odd if $n$ is odd.`: two predicates of one subject)
    let body := flat is
    let cases : Bool := (Flex.casesForm body).isSome || (Flex.ifFront body).any (fun x => (Flex.casesForm x.2).isSome)
    match (if cases then casesApart is else some (.ok is)) with
    | none => none
    | some (.error msg) => finding .claim is msg
    | some (.ok x) => match run .claim claimsOf x with
      | none => if rangeBehindIf e is then finding .claim is unclearWithRange else if cases then finding .claim is unclearBehind else
        if rangeParted e x then parted is else none
      | some (.ok r) => if !r.hard && rangeParted e x true then parted is else some (.ok r)
      | r => r

/-- `readWith`: a phrase introduces its letter, whatever the running text calls by it. Where a sentence is not read so, the finding is the one with the letter of the text. -/
def read (parse : List PTok → Option Sent) (vars names constants : List Codes) (toks : List PTok) (reworded : Bool := false) (together : List (Nat × Nat) := [])
    (ofResult given loose ofText indices : List Codes := []) (domains : List (Codes × MT) := []) (strange : List Codes := []) :
    Option (Except (Codes × Bool) Reading) :=
  let go (anewOfText : Bool) := readWith anewOfText parse vars names constants toks reworded together ofResult given loose ofText indices domains strange
  match go true with
  | some (.ok r) => some (.ok r)
  | r => if !ofText.any (Natural.phraseLetters (items (sentenceBody (punctuationOut toks)))).contains then r else match go false with
    | some (.ok _) => r
    | r => r

/-! ### A sentence that says the one before it again

`Let $x$ be a real number. If $x>1$, then $x^2>1$. That is, $x^2-1>0$.`: the last sentence is about the `x` of the condition, and says nothing of the other ones. -/

/-- What follows the words with which a sentence says the one before it again: `That is, $B$.`, `In other words, $B$.`, `This means that $B$.` -/
def restating (is : Items) : Option Items :=
  let fronts : List (List Codes) := [ph!"that is to say", ph!"that is", ph!"in other words", ph!"in other terms", ph!"equivalently", ph!"put differently",
    ph!"to put it differently", ph!"put another way", ph!"to put it another way", ph!"stated differently", ph!"stated otherwise", ph!"said differently",
    ph!"differently put", ph!"otherwise said", ph!"this means that", ph!"this means", ph!"this is to say that", ph!"this says that"]
  let front (is : Items) : Option Items := (fronts.findSome? fun w => afterWords w is).map dropComma
  (front is).orElse fun _ => (after Natural.joins is).bind fun r => front (dropComma r)

/-- The letters that the conditions of a sentence are about (`x` of `If $x>1$, then $A$` and of `$A$ whenever $x>1$`), those that its phrases introduce
(`For all $x>1$ we have $A$`, `there is $x>1$ with $A$`), and those that the rest names and does not bind. -/
structure About where
  conds : List Codes := []
  own : List Codes := []
  free : List Codes := []

def saysAbout (is : Items) : About :=
  let conds : List Codes := [w!"if", w!"whenever", w!"when", w!"provided", w!"unless", w!"once", w!"assuming", w!"case"]
  let phrases : List Codes := [w!"for", w!"every", w!"each", w!"any", w!"all", w!"no", w!"some", w!"there", w!"exists", w!"exist"]
  let free (i : Item) : List Codes := match i with
    | .mt ts => (match Natural.sequenceLetter ts with
      | some a => [a]
      | none => let bound := Natural.setLetters ts ++ boundOnly ts; (Natural.letters ts).filter (!bound.contains ·))
    | _ => []
  let heads (i : Item) : List Codes := match i with | .mt ts => headsOf ts | _ => []
  let rec go : Nat → Items → About
    | 0, _ | _, [] => {}
    | f + 1, i :: r =>
      -- (an equivalence is no condition)
      if starts ph!"if and only if" (i :: r) then go f (r.drop 3)
      else if i.isIn conds then
        let a := match r.findIdx? (·.key == w!"then") with
          | some k => r.take k
          | none => r.takeWhile (·.key != [44])
        let t := go f (r.drop a.length)
        { t with conds := a.flatMap heads ++ t.conds }
      else if i.isIn phrases then
        let ws := r.takeWhile (!·.isM)
        match r.drop ws.length with
        | j :: r' =>
          if ws.length ≤ 5 && !has ([[44], [58], [59], w!"of", w!"in", w!"on", w!"from", w!"to", w!"by", w!"that", w!"such", w!"with", w!"we", w!"then"] ++ conds) ws then
            let t := go f r'
            { t with own := heads j ++ t.own, free := (free j).filter (!(heads j).contains ·) ++ t.free }
          else go f r
        | [] => {}
      else let t := go f r; { t with free := free i ++ t.free }
  -- (`$x>1$ implies $x^2>1$`, `$x>1$ only if $x>0$`)
  match cut [ph!"if and only if", ph!"implies", ph!"imply", ph!"only if"] is with
  | some (a, w, b) => if w.length == 4 then go (is.length + 1) is else
    let t := go (is.length + 1) b
    { t with conds := a.flatMap heads ++ t.conds }
  | none => go (is.length + 1) is

/-- The conditions and ranges under which a sentence says what it says, as they stand in front of a sentence: `if $x>1$, then` of `If $x>1$, then $A$.` and of
`$A$ whenever $x>1$.`, `for all $x>1$,` of `For all $x>1$ we have $A$.` and of `$A$ for all $x>1$.` None where its statements do not have the same ones. -/
def frontWords (is : Items) : Option Items :=
  let is := bareSentence is
  let is := match leadingCondition is with | [[q]] => q | _ => is
  let is := match binderComma is with | [[q]] => q | _ => is
  let (pre, b) := front 4 is
  let more (x : Items) : Bool := has ([w!"if", w!"iff", w!"when", w!"whenever", w!"unless", w!"provided", w!"only", w!"otherwise", w!"implies", w!"imply", w!"respectively",
    w!"for", w!"every", w!"each", w!"all", w!"any", w!"no", w!"some", w!"there", [59]]) x
  if !pre.isEmpty then (if more b then none else some pre) else
  match conditionAtEnd b with
  | some (x, w, y) => if iffWords.contains w || more x || more y then none else some (say (posOf y) ph!"if" ++ dropCommaEnd y ++ say (posOf y) ph!", then")
  | none => match binderAtEnd b with
    | some (x, q) => if more x then none else some q
    | none => match quantifiedSubject b with
      | some (np, x) => if more x then none else some (say (posOf np) ph!"for" ++ np ++ say (posOf np) ph!",")
      | none => none

/-- A sentence `toks` that says the one before it, `before`, again, and names a letter of the text (`known`) without the condition that it has there: the finding, and, where the words
leave no doubt, the sentence with this condition. Not where it speaks of other letters (`If $x\in A$, then $x\in B$. That is, $A\subseteq B$.`): it is about all the `x`. -/
def saidAgain (known : List Codes) (before toks : List PTok) : Option (Codes × Option (List PTok)) := do
  let ts := arrowsOut (punctuationOut toks)
  let body := sentenceBody ts
  let r ← restating (items body)
  let p := items (sentenceBody (arrowsOut (punctuationOut before)))
  if r.isEmpty || has Grammar.wAbsurd p || has [w!"let", w!"suppose", w!"assume", w!"define", w!"denote", w!"recall", w!"why"] (r.take 3) then none
  let a := saysAbout p
  let b := saysAbout r
  let named := b.free.filter fun v => !(b.conds ++ b.own).contains v
  let still (v : Codes) : Bool := known.contains v && !(b.conds ++ b.own).contains v
  let conds := a.conds.filter still
  let shared := ((conds ++ a.own.filter still).filter a.free.contains).eraseDups
  -- (`If $n=1$, then $x=0$. That is, $x+1=1$.`)
  let v ← if shared.isEmpty then (if meet named a.free then conds.head? else none) else shared.find? named.contains
  let definition : Bool := has [w!"called", w!"call", w!"say", w!"said", w!"define", w!"defined", w!"denote", w!"denotes", w!"denoted", w!"write", w!"means"] p
  if definition then return (w!"the sentence before this one is a definition, and this one says its condition again as a statement about every $" ++ v ++
    w!"$: say it in the definition itself (if $x>1$, that is, $x-1>0$)", none)
  let msg : Codes := w!"this sentence says the one before it again, without the condition that $" ++ v ++ w!"$ has there: repeat the condition (That is, if $x>1$, then …)"
  let plain : Bool := !has [w!"or", w!"either", w!"neither", w!"nor", w!"implies", w!"imply", w!"implying", w!"equivalent", w!"iff", w!"if", w!"only", w!"unless", w!"whenever",
    w!"when", w!"provided", w!"otherwise", w!"respectively", [58], [59]] r && !has [w!"suppose", w!"assume", w!"let"] (p.take 4) && shared.all named.contains
  let pos := posOf (items body)
  return (msg, if !plain then none else (frontWords p).map fun q =>
    (flat q).map (fun t => { t with pos }) ++ flat r ++ ts.drop body.length)

end Compose

end Leanify
