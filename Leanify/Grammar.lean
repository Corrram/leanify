import Leanify.Segment

/-! # The sentence grammar

A sentence is read as a sequence of chunks: words, punctuation, inline formulas,
displays and references. The grammar is a fixed list of constructions of
mathematical English. Each has one documented reading (see `Elab`). A sentence
that matches none of them completely is prose: it is kept and shown, but it
asserts nothing checkable. A partial match is never accepted. -/
namespace Leanify

inductive Chunk where
  | w (word : Codes)
  | p (c : Nat)
  | m (toks : List MTok)
  | d (toks : List MTok) (labels : List Codes)
  | r (kind : RefKind) (arg : Codes)
  | x
  deriving Repr, Inhabited, Lean.ToExpr

namespace Grammar

def lower (c : Codes) : Codes := c.map fun x => if 65 ≤ x && x ≤ 90 then x + 32 else x

/-- Whether a command in a formula is a letter: a Greek one, or a letter with a mark, with an index or in a font that is one sign (`x'`, `x_1`, `Math.fusedName`). -/
def isLetterName (n : Codes) : Bool := Math.greekNames.contains n || Math.isMarked n || Math.isOwnName n || Math.isFontName n

/-- Whether a name is one of an index (`Math.isIndexName`), also with a numeral below it: `n`, `n'`, `n_1`. -/
def isIndexNamed (v : Codes) : Bool :=
  let b := v.takeWhile (· != 95)
  let i := v.drop (b.length + 1)
  Math.isIndexName v || (!i.isEmpty && i.all (fun c => 48 ≤ c && c ≤ 57) && Math.isIndexName b)

/-- The sign of a name (`Math.keyTok`), also of one with a numeral below it: `x_1`, `\lambda_1` (`Math.isOwnName`). -/
def nameTok (v : Codes) : Option Tok :=
  let b := v.takeWhile (· != 95)
  let i := v.drop (b.length + 1)
  if !i.isEmpty && i.all fun c => 48 ≤ c && c ≤ 57 then (Math.keyTok b).map fun _ => .cmd ([64, 58] ++ v) else Math.keyTok v

def isSig : List MTok → Bool := fun ts => ts.contains (.cmd w!"to")

/-- Drop a final period or comma of a display (it belongs to the sentence). -/
def hoist (ts : List MTok) : List MTok × Option Nat :=
  -- a final period may sit inside nested environments; a comma only at top level
  let rec go : List MTok → List MTok → Option (List MTok × Nat)
    | [], _ => none
    | t :: rest, after =>
      match t with
      | .finish _ | .rb | .row => go rest (t :: after)
      | .sym 46 => some (rest.reverse ++ after, 46)
      | .sym 44 => if after.isEmpty then some (rest.reverse ++ after, 44) else none
      | _ => none
  match go ts.reverse [] with
  | some (r, c) => (r, some c)
  | none => (ts, none)

/-- Group a sentence's tokens into chunks. -/
def chunks : Nat → List PTok → List Chunk → Option (List Chunk)
  | 0, _, _ => none
  | _ + 1, [], acc => some acc.reverse
  | f + 1, t :: ts, acc =>
    match t.tok with
    | .word w => chunks f ts (.w (lower w) :: acc)
    | .punct c => chunks f ts (.p c :: acc)
    | .ref k a => chunks f ts (.r k a :: acc)
    | .mopen =>
      let body := ts.takeWhile (fun p => p.tok != .mclose)
      match Math.simplify (body.length + 1) body with
      | some ms =>
        let (ms, punct) := hoist ms
        -- (`$\sim$` alone: the symbol as a name, as `${\sim}$` is)
        let ms := match ms with
          | [MTok.cmd n] => if Math.nameSyms.contains n then [MTok.id ([92] ++ n)] else ms
          | _ => ms
        let acc := Chunk.m ms :: acc
        let acc := match punct with | some c => .p c :: acc | none => acc
        chunks f (ts.drop (body.length + 1)) acc
      | none => none
    | .begin e =>
      if Lex.wDisplayEnvs.contains e then
        let body := ts.takeWhile (fun p => p.tok != .finish e)
        let labels := body.filterMap fun p => match p.tok with | .ref .label l => some l | _ => none
        match Math.simplify (body.length + 1) body with
        | some ms =>
          let (ms, punct) := hoist ms
          let acc := Chunk.d ms labels :: acc
          let acc := match punct with | some c => .p c :: acc | none => acc
          chunks f (ts.drop (body.length + 1)) acc
        | none => none
      else chunks f ts (.x :: acc)
    | _ => chunks f ts (.x :: acc)

/-- A sequence of exact (lower-case) words. -/
def kw : List Codes → List Chunk → Option (List Chunk)
  | [], cs => some cs
  | w :: ws, .w v :: cs => if v == w then kw ws cs else none
  | _, _ => none

/-- The words of a noun phrase before its complement or its condition: `ideals` of `ideals of $K$`. -/
def nounHead (cs : List Chunk) : List Chunk := cs.takeWhile fun c => match c with
  | .w w => ![w!"of", w!"with", w!"in", w!"on", w!"at", w!"over", w!"to", w!"from", w!"against", w!"along", w!"under", w!"satisfying"].contains w
  | .p 45 => true
  | _ => false

/-- The number words up to six. -/
def smallNumbers : List Codes := [w!"one", w!"two", w!"three", w!"four", w!"five", w!"six"]

/-- The words with which a further statement begins (`$A$, and $B$`, `$A$, so $B$`). -/
def nextWords : List Codes := [w!"and", w!"but", w!"so", w!"hence", w!"thus", w!"therefore", w!"while", w!"whereas"]

def punct (c : Nat) : List Chunk → Option (List Chunk)
  | .p d :: cs => if c == d then some cs else none
  | _ => none

def optPunct (c : Nat) (cs : List Chunk) : List Chunk := (punct c cs).getD cs

def mathChunk : List Chunk → Option (List MTok × List Chunk)
  | .m ts :: cs => some (ts, cs)
  | _ => none

/-- The names of a formula that the text writes as one sign with a numeral below it: `x_1` and `x_2` where it has no `x` alone (`Marks.ownNames`). -/
def oneSignNames (ts : List MTok) : List Codes :=
  (ts.filterMap fun t => match t with
    | .id n => if !n.contains 95 then none else (match Math.ownTerm n with | .sub (.id _) (.num _) => some n | _ => none)
    | _ => none).eraseDups

/-- A formula in which these names are letters: `x_1` is the letter `x_1`, and not the value of `x` at `1`. -/
def asOneSign (names : List Codes) : Nat → MT → MT
  | 0, m => m
  | f + 1, m =>
    let go := asOneSign names f
    match m with
    | .sub (.id b) (.num i) =>
      let n := b ++ [95] ++ (Nat.toDigits 10 i).map Char.toNat
      if names.contains n then .id n else m
    | .id n => .id n
    | .num n => .num n
    | .sub b i => .sub (go b) (go i)
    | .sup b e => .sup (go b) (go e)
    | .hat x => .hat (go x)
    | .app h args => .app (go h) (args.map go)
    | .add x y => .add (go x) (go y)
    | .minus x y => .minus (go x) (go y)
    | .mul x y => .mul (go x) (go y)
    | .div x y => .div (go x) (go y)
    | .neg x => .neg (go x)
    | .abs x => .abs (go x)
    | .frac x y => .frac (go x) (go y)
    | .minm xs => .minm (xs.map go)
    | .maxm xs => .maxm (xs.map go)
    | .int lo hi body w => .int (go lo) (go hi) (go body) w
    | .tuple xs => .tuple (xs.map go)
    | .interval a b => .interval (go a) (go b)
    | .ival a b l r => .ival (go a) (go b) l r
    | .setOf pat dom conds => .setOf (go pat) (go dom) (conds.map go)
    | .setCond pat conds => .setCond (go pat) (conds.map go)
    | .image e w dom => .image (go e) w (go dom)
    | .mapsto pat body => .mapsto (go pat) (go body)
    | .chain x rest => .chain (go x) (rest.map fun (r, y) => (r, go y))
    | .cases rows => .cases (rows.map fun (a, b) => (go a, go b))
    | .sig n d c => .sig (go n) (go d) (go c)
    | .conj xs => .conj (xs.map go)
    | .equiv x y => .equiv (go x) (go y)
    | .text w => .text w
    | .extr b st => .extr b (go st)
    | .bound b st => .bound b (go st)
    | .bigop b w lo hi body => .bigop b w (go lo) (go hi) (go body)
    | .lnot x => .lnot (go x)
    | .land x y => .land (go x) (go y)
    | .lor x y => .lor (go x) (go y)
    | .limp x y => .limp (go x) (go y)
    | .liff x y => .liff (go x) (go y)
    | .quant b vs dom body => .quant b vs (go dom) (go body)
    | .finset xs => .finset (xs.map go)
    | .limit w t body => .limit w (go t) (go body)

/-- What the parser of formulas reads, with the letters of the text that have a numeral below them as letters (`asOneSign`). -/
def withOneSigns (parse : List MTok → Option MT) (ts : List MTok) : Option MT :=
  let names := oneSignNames ts
  if names.isEmpty then parse ts else (parse ts).map (asOneSign names (ts.length + 8))

def readFormula (ts : List MTok) : Option MT := withOneSigns Math.parseFormula ts

def readDisplay (ts : List MTok) : Option MT := withOneSigns Math.parseDisplay ts

def readSig (ts : List MTok) : Option MT := withOneSigns Math.parseSig ts

/-- `a_n\to L`: the limit of the term as its index tends to `∞` (a term with a letter as
subscript). -/
def seqLimitMT (ts : List MTok) : Option MT := do
  let j ← ts.findIdx? (· == .cmd w!"to")
  let a ← readFormula (ts.take j)
  let l ← readFormula (ts.drop (j + 1))
  let v ← seqIndex 12 a
  let c ← readFormula [.cmd w!"infty"]
  some (.app (.id w!"@tendsto") [.limit v c a, l])
where
  /-- The letter that is the subscript of a term (`n` of `a_n`, `1/a_n`, `f(x_n)`). -/
  seqIndex : Nat → MT → Option Codes
    | 0, _ => none
    | k + 1, m => match m with
      | .sub _ (.id n) => some n
      | .sup b e => seqIndex k b <|> seqIndex k e
      | .add x y | .minus x y | .mul x y | .div x y | .frac x y => seqIndex k x <|> seqIndex k y
      | .neg x | .abs x => seqIndex k x
      -- (`f(x_n)\to f(a)`, `d(x_n,a)\to0`: the term under a function)
      | .app h xs => seqIndex k h <|> xs.findSome? (seqIndex k)
      | _ => none

/-- `A\to L`, `A\sim B`, `A=o(B)` and `A=O(B)` (the tokens `ts`) as `v\to c` (the tokens
`ts2`): the limit of `A` is `L`, of `A/B` is `1`, of `A/B` is `0`; and `|A|\le C|B|` near `c`
for some `C` (the marker `@bigO`). -/
def asLimitMT (ts ts2 : List MTok) : Option MT := do
  let i ← ts2.findIdx? (· == .cmd w!"to")
  let v ← match ts2.take i with
    | [.id v] => some v
    | [.cmd c] => if isLetterName c then some (Math.cmdKey c) else none
    | _ => none
  let c ← readFormula (ts2.drop (i + 1))
  -- (the limit exists and is `l`, the marker `@tendsAs`: as a statement it says that the limit
  -- exists, so that as a hypothesis it needs no side condition, as `$a_n\to L$` without `as`)
  let lim (e : MT) (l : MT) : MT := .app (.id w!"@tendsAs") [.limit v c e, l]
  let m ← match ts.findIdx? (· == .cmd w!"to"), ts.findIdx? (· == .cmd w!"sim") with
    | some j, _ => do
      let a ← readFormula (ts.take j)
      let l ← readFormula (ts.drop (j + 1))
      some (lim a l)
    | none, some j => do
      let a ← readFormula (ts.take j)
      let b ← readFormula (ts.drop (j + 1))
      some (lim (.frac a b) (.num 1))
    | none, none => do
      match ← readFormula ts with
      | .chain a [(.eq, .app (.id [111]) [b])] => some (lim (.frac a b) (.num 0))
      | .chain a [(.eq, .app (.id [79]) [b])] => some (.app (.id w!"@bigO") [.limit v c a, b])
      | _ => none
  some m

def formula (cs : List Chunk) : Option (MT × List Chunk) := do
  let (ts, rest) ← mathChunk cs
  match readDisplay ts with
  | some m => some (m, rest)
  | none =>
    let ts := Math.dropAlso ts
    -- (`$a_n\to0$`, without `as $n\to\infty$`)
    if (kw [w!"as"] rest).isNone then
      if let some m := seqLimitMT ts then return (m, rest)
    -- `$a,b>0$`: each name with the bound after the last (`a>0` and `b>0`)
    let parts := (Math.commaParts (ts.length + 1) 0 [] ts []).filter (!·.isEmpty)
    if parts.length < 2 then none else
    let last ← parts.getLast?
    let i ← last.findIdx? fun t => (Math.relOf t).isSome
    let suffix := last.drop i
    let names := parts.dropLast ++ [last.take i]
    if !names.all (fun n => match n with | [.id _] | [.cmd _] => true | _ => false) then none
    let ms ← names.mapM fun n => readFormula (n ++ suffix)
    some (.conj ms, rest)


/-- `$φ$ and $ψ$`, two conditions joined by the word: `φ\land ψ`. Where one of the formulas may be an object (`$x$`), the conjunction of two
statements and nothing else: `x\land y=1` is also written for the operation, `\min\{x,y\}=1`, which the word never means. -/
def andOf (p q : MT) : MT :=
  let states (m : MT) : Bool := match m with
    | .chain _ (_ :: _) | .lor _ _ | .land _ _ | .lnot _ | .limp _ _ | .liff _ _ | .quant _ _ _ _ | .conj _ | .sig _ _ _ | .app (.id (64 :: _)) _ => true
    | _ => false
  if states p && states q then .land p q else .conj [p, q]

/-- `$φ$ and $ψ$ [and $χ$]`, `$φ$ or $ψ$`: statements joined by one connective, without a
comma, as one side of an equivalence (`$x<y$ if and only if $x\le y$ and $x\ne y$`): the
conjunction or the disjunction. A formula that states nothing (`$x$`, before more words) is
not joined. -/
def formulaJoin (cs : List Chunk) : Option (MT × List Chunk) := do
  let (p, r) ← formula cs
  let states (m : MT) : Bool := match m with
    | .chain _ (_ :: _) | .lor _ _ | .land _ _ | .lnot _ | .quant _ _ _ _ => true
    | _ => false
  let rec go : Nat → Option Bool → MT → List Chunk → MT × List Chunk
    | 0, _, p, r => (p, r)
    | g + 1, kind, p, r =>
      let step (isAnd : Bool) (r' : List Chunk) : Option (MT × List Chunk) :=
        if kind.any (· != isAnd) then none else
        match formula r' with
        | some (q, r'') => if states q then some (go g (some isAnd) (if isAnd then .land p q else .lor p q) r'') else none
        | none => none
      match (kw [w!"and"] r >>= step true) <|> (kw [w!"or"] r >>= step false) with
      | some res => res
      | none => (p, r)
  if states p then some (go 6 none p r) else some (p, r)

def sig (cs : List Chunk) : Option (MT × List Chunk) := do
  let (ts, rest) ← mathChunk cs
  let m ← readSig ts
  some (m, rest)

/-- `\hat x` or `\hat{x}` (or `\widehat`) at the start of `ts`: the name `\hat{x}` and
the tokens after it. -/
def hatName : List MTok → Option (Codes × List MTok)
  | .cmd h :: .id n :: r | .cmd h :: .lb :: .id n :: .rb :: r =>
    if h == w!"hat" || h == w!"widehat" then some ([92] ++ w!"hat{" ++ n ++ [125], r) else none
  | _ => none

/-- A list of variables `x_1,\ldots,x_n` (`x_0,x_1,\dots,x_{N-1}`, `\varepsilon_1,\ldots,\varepsilon_N`):
the terms `x_i` of a sequence `x`, for the integers `i` from the first index to the last.
Its name, the tokens of the name, and the two indices. The terms written before the dots
are the first ones (`x_1,x_2,\ldots`). -/
def seqVars (ts : List MTok) : Option (Codes × List MTok × MT × MT) := do
  let parts := Math.commaParts (ts.length + 1) 0 [] ts []
  if parts.length < 3 then none else
  let first ← parts.head?
  let last ← parts.getLast?
  let mid := (parts.drop 1).dropLast
  let dots := match mid.getLast? with | some [t] => Math.isDots t | _ => false
  if !dots then none else
  let (x, lo) ← match readFormula first with
    | some (.sub (.id x) lo) => some (x, lo)
    | _ => none
  let hi ← match readFormula last with
    | some (.sub (.id y) hi) => if y == x then some hi else none
    | _ => none
  let consecutive := mid.dropLast.zipIdx.all fun (p, k) =>
    match readFormula p, lo with
    | some (.sub (.id y) (.num m)), .num l => y == x && m == l + k + 1
    | _, _ => false
  if !consecutive then none else
  some (x, first.takeWhile (· != .sym 95), lo, hi)

/-- A sequence variable with a bound written after its last term (`a_1,\ldots,a_n\ge1`):
the list, and the bound (`\ge1`; empty without one). -/
def seqBound (ts : List MTok) : Option (List MTok × List MTok) := do
  let last ← (Math.commaParts (ts.length + 1) 0 [] ts []).getLast?
  let k := (last.findIdx? fun t => (Math.relOf t).isSome).getD last.length
  let list := ts.take (ts.length - (last.length - k))
  let _ ← seqVars list
  some (list, ts.drop list.length)

/-- `independent and identically distributed` as the one word `iid` (the `and` is not
between two adjectives of the noun, `with $φ$ and …`). -/
def normIID : List Chunk → List Chunk
  | .w a :: .w b :: .w c :: .w d :: rest =>
    if a == w!"independent" && b == w!"and" && c == w!"identically" && d == w!"distributed" then .w w!"iid" :: normIID rest
    else .w a :: normIID (.w b :: .w c :: .w d :: rest)
  | c :: rest => c :: normIID rest
  | [] => []

/-- Adjectives about several variables together, among the words `ws`: `distinct`
(`pairwise distinct`), `relatively prime` or `coprime` (`pairwise …`), `disjoint` (`pairwise …`). The other words, and
the properties found (`distinct`, `coprime`, `pairwise coprime`). -/
def collectiveWords : Nat → List Chunk → List Chunk × List Codes
  | 0, ws => (ws, [])
  | f + 1, ws =>
    let setsAhead (r : List Chunk) : Bool := match r with
      | [] => true
      | .w a :: _ => a == w!"and" || r.any fun c => match c with
        | .w w => [w!"sets", w!"subsets", w!"intervals", w!"events", w!"unions", w!"supports"].contains w
        | _ => false
      | _ => false
    let found : Option (Codes × List Chunk) :=
      ((kw [w!"pairwise", w!"distinct"] ws <|> kw [w!"distinct"] ws).map (w!"distinct", ·)) <|>
      ((kw [w!"pairwise", w!"relatively", w!"prime"] ws <|> kw [w!"pairwise", w!"coprime"] ws).map
        (w!"pairwise coprime", ·)) <|>
      ((kw [w!"relatively", w!"prime"] ws <|> kw [w!"coprime"] ws).map (w!"coprime", ·)) <|>
      -- (of sets; a noun of a vocabulary may begin with this word)
      (((kw [w!"pairwise", w!"disjoint"] ws <|> kw [w!"mutually", w!"disjoint"] ws).filter setsAhead).map (w!"pairwise disjoint", ·)) <|>
      (((kw [w!"disjoint"] ws).filter setsAhead).map (w!"disjoint", ·)) <|>
      -- (of integers, `consecutiveStep`)
      ((kw [w!"consecutive"] ws).map (w!"consecutive", ·)) <|>
      -- (of random variables)
      ((kw [w!"independent", w!"and", w!"identically", w!"distributed"] ws <|> kw [w!"i.i.d."] ws <|>
        kw [w!"iid"] ws <|> kw [w!"i", w!"."] ws).map (w!"iid", ·)) <|>
      ((kw [w!"independent"] ws <|> kw [w!"mutually", w!"independent"] ws).map (w!"independent", ·)) <|>
      ((kw [w!"identically", w!"distributed"] ws).map (w!"identically distributed", ·)) <|>
      -- (of vectors: the family)
      ((kw [w!"linearly", w!"independent"] ws).map (w!"linearly independent", ·)) <|>
      ((kw [w!"linearly", w!"dependent"] ws).map (w!"linearly dependent", ·)) <|>
      -- (of three points)
      ((kw [w!"noncollinear"] ws <|> kw [w!"non", w!"collinear"] ws <|> kw [w!"not", w!"collinear"] ws).map (w!"noncollinear", ·)) <|>
      ((kw [w!"collinear"] ws).map (w!"collinear", ·)) <|>
      -- (of vectors of an inner product space: any two; `orthogonal matrices` are each orthogonal)
      (if !(ws.any fun c => match c with | .w w => w == w!"vectors" || w == w!"elements" | _ => false) then none else
        (kw [w!"pairwise", w!"orthogonal"] ws <|> kw [w!"mutually", w!"orthogonal"] ws <|> kw [w!"orthogonal"] ws).map
          (w!"orthogonal", ·))
    match found, ws with
    | some (p, rest), _ => let (ws', ps) := collectiveWords f rest; (ws', p :: ps)
    | none, c :: rest => let (ws', ps) := collectiveWords f rest; (c :: ws', ps)
    | none, [] => ([], [])

/-- How far each of `consecutive NOUNS` is from the one before, by the words `np` of the noun phrase: `1` for integers, also `positive integers` and `elements
of $\mathbb{N}$`, `2` for odd or even ones, `3` for `multiples of $3$`. Of other objects (`primes`, `zeros of $f$`, `integers divisible by $3$`) the words
give no such number. Without a noun, `$a$ and $b$ are consecutive`, it is `1` (what the letters are is looked at in `Natural.consecutiveIssue`). -/
def consecutiveStep (np : List Chunk) : Option Nat :=
  let among (l : List Codes) (c : Chunk) : Bool := match c with | .w w => l.contains w | _ => false
  let parity := np.filter (among [w!"odd", w!"even"])
  let said := np.filter fun c => !among [w!"odd", w!"even", w!"positive", w!"negative", w!"nonnegative", w!"nonpositive", w!"non", w!"and"] c &&
    !(match c with | .p 45 => true | _ => false)
  -- (a bound behind the noun, `greater than $2$`, `between $1$ and $9$`: no integer between two of them is left out)
  let bound := said.dropWhile fun c => !among [w!"greater", w!"larger", w!"less", w!"smaller", w!"at", w!"between"] c
  let bounded : Bool := bound.all fun c => among [w!"greater", w!"larger", w!"less", w!"smaller", w!"at", w!"between", w!"than", w!"least", w!"most", w!"or", w!"equal",
    w!"to"] c || (match c with | .m _ => true | _ => false)
  let whole (ts : List MTok) : Bool := match readFormula ts with
    | some (.id n) => n == w!"\\mathbb{Z}" || n == w!"\\mathbb{N}"
    | some (.setOf (.id v) (.id n) _) => v == Math.intervalVar && n == w!"\\mathbb{Z}"
    | _ => false
  let step : Nat := if parity.isEmpty then 1 else 2
  if parity.length > 1 || !bounded then none else
  match said.take (said.length - bound.length) with
  | [] => some step
  | [.w n] => if [w!"integers", w!"integer"].contains n || (!parity.isEmpty && [w!"numbers", w!"number"].contains n) then some step else none
  | [.w a, .w n] => if [w!"natural", w!"whole"].contains a && [w!"numbers", w!"number"].contains n then some step else none
  | [.w n, .w p, .m ts] =>
    if n == w!"multiples" && p == w!"of" && parity.isEmpty then
      match readFormula ts with
      | some (.num k) => if k == 0 then none else some k
      | _ => none
    else if [w!"elements", w!"members"].contains n && p == w!"of" && whole ts then some step
    else if n == w!"integers" && p == w!"in" && (whole ts || (match readFormula ts with | some (.interval ..) | some (.ival ..) => true | _ => false)) then some step
    else none
  | _ => none

/-- The mark of `consecutive` before a noun of which `consecutiveStep` has no number, with the words of the noun (a finding of `Elab.term`). -/
def consecutiveMark (np : List Chunk) : MT :=
  let ws := (np.takeWhile fun c => match c with
    | .w w => ![w!"of", w!"in", w!"on", w!"that", w!"which", w!"with"].contains w
    | .p 45 => true
    | _ => false).filterMap fun c => match c with | .w w => some w | _ => none
  .app (.id w!"@consecutive") [.id (ws.intersperse [32]).flatten]

/-- The condition the collective properties `ps` put on the variables `vars` (several
variables, each possibly with a bound, or one sequence `x_1,\ldots,x_n`): any two of
them are different (`distinct`), have greatest common divisor `1` (`pairwise
coprime`) or no common element (`pairwise disjoint`); `coprime` and `disjoint` of exactly two
variables: of more they are ambiguous. `np`: the other words of the noun phrase (for `consecutive`). -/
def collectiveCond (ps : List Codes) (vars : List (List MTok)) (np : List Chunk) : Option MT := do
  let pairCond (p : Codes) (a b : MT) : MT :=
    if p == w!"distinct" then .chain a [(.ne, b)]
    else if p == w!"orthogonal" then .chain (.app (.id w!"@inner") [a, b]) [(.eq, .num 0)]
    else if p == w!"disjoint" || p == w!"pairwise disjoint" then .chain (.app (.id w!"\\cap") [a, b]) [(.eq, .id w!"\\emptyset")]
    else .chain (.app (.id w!"\\gcd") [a, b]) [(.eq, .num 1)]
  let name (v : List MTok) : List MTok := v.takeWhile fun t => (Math.relOf t).isNone
  -- (random variables: independent, identically distributed, both)
  let rvConds (p : Codes) : Option (List MT) := do
    let kinds : List Codes :=
      if p == w!"independent" then [w!"@indep"] else if p == w!"identically distributed" then [w!"@identdist"]
      else if p == w!"iid" then [w!"@indep", w!"@identdist"] else []
    if kinds.isEmpty then none
    match vars with
    | [ts] => do
      let (list, _) ← seqBound ts
      let (x, _, lo, hi) ← seqVars list
      some (kinds.map fun k => MT.app (.id (k ++ w!"seq")) [.id x, lo, hi])
    | _ => do
      let ms ← vars.mapM fun v => readFormula (name v)
      some (kinds.map fun k => MT.app (.id k) ms)
  -- (a family with an adjective of sets of the vocabulary, `linearly independent`: its terms
  -- are distinct and their set has it; `linearly dependent`: not so)
  let famCond (p : Codes) : Option MT := do
    let (adj, neg) ← if p == w!"linearly independent" then some (p, false)
      else if p == w!"linearly dependent" then some (w!"linearly independent", true) else none
    let c ← match vars with
      | [ts] => do
        let (list, _) ← seqBound ts
        let (x, _, lo, hi) ← seqVars list
        some (MT.app (.id w!"@familyseq") [.id ([64] ++ adj), .id x, lo, hi])
      | _ => do
        let ms ← vars.mapM fun v => readFormula (name v)
        some (MT.app (.id w!"@family") (.id ([64] ++ adj) :: ms))
    some (if neg then .lnot c else c)
  -- (consecutive numbers: each the one before plus one, in their order; odd or even ones plus two)
  let consecCond (p : Codes) : Option MT := do
    if p != w!"consecutive" then none
    let some step := consecutiveStep np | some (consecutiveMark np)
    match vars with
    | [ts] => do
      let (list, _) ← seqBound ts
      let (x, _, lo, hi) ← seqVars list
      let i := w!"i@"
      some (.quant true [i] (.setOf (.id i) (.id w!"\\mathbb{Z}") [.chain lo [(.le, .id i), (.lt, hi)]])
        (.chain (.sub (.id x) (.add (.id i) (.num 1))) [(.eq, .add (.sub (.id x) (.id i)) (.num step))]))
    | _ => do
      let ms ← vars.mapM fun v => readFormula (name v)
      if ms.length < 2 then none
      some (.conj ((ms.zip (ms.drop 1)).map fun (a, b) => MT.chain b [(.eq, .add a (.num step))]))
  let conds ← ps.mapM fun p => do
    if p == w!"consecutive" then return ← consecCond p
    if let some c := famCond p then return c
    -- (three points on one line, or not)
    if p == w!"collinear" || p == w!"noncollinear" then
      let [a, b, c] ← vars.mapM fun v => readFormula (name v) | none
      let m := MT.app (.id w!"@collinear") [a, b, c]
      return (if p == w!"noncollinear" then .lnot m else m)
    if let some cs := rvConds p then
      return (cs.drop 1).foldl (fun acc c => MT.land acc c) (cs.headD (.id w!"@none"))
    match vars with
    | [ts] => do
      -- a sequence: any two terms with different indices of its range
      let (list, _) ← seqBound ts
      let (x, _, lo, hi) ← seqVars list
      if p == w!"coprime" || p == w!"disjoint" then none else
      let range (v : Codes) : MT := .setOf (.id v) (.id w!"\\mathbb{Z}") [.chain lo [(.le, .id v), (.le, hi)]]
      -- (names that are no variable of the article, and no existential threshold `@…`)
      let (i, j) := (w!"i@", w!"j@")
      some (.quant true [i] (range i) (.quant true [j] (range j)
        (.limp (.chain (.id i) [(.ne, .id j)]) (pairCond p (.sub (.id x) (.id i)) (.sub (.id x) (.id j))))))
    | _ => do
      let ms ← vars.mapM fun v => readFormula (name v)
      if (p == w!"coprime" || p == w!"disjoint") && ms.length != 2 then none else
      let pairs := ms.zipIdx.flatMap fun (a, k) => (ms.drop (k + 1)).map (a, ·)
      some (.conj (pairs.map fun (a, b) => pairCond p a b))
  match conds with
  | [c] => some c
  | cs => some (.conj cs)

/-- The name of a letter with a subscript that is a letter or a number (`d_0`, `n_k`,
`x_{12}`): one variable, as in `an integer $d_0$` and `$x_0\in A$` (a bound on it,
`$d_0\ge1$`, binds the same name). -/
def subNameOf (ts : List MTok) : Option Codes :=
  if ts.any (fun t => (Math.relOf t).isSome || t == .cmd w!"in" || t == .sym 44) then none else
  match readFormula ts with
  | some (.sub (.id k) (.id i)) => some (k ++ [95] ++ i)
  | some (.sub (.id k) (.num n)) => some (k ++ [95] ++ (Nat.toDigits 10 n).map Char.toNat)
  | _ => none

def subName (ts : List MTok) : Bool := (subNameOf ts).isSome

/-- Binder formulas `x\in A`, `u,v\in A`, `(x,z)\in A^2` (each coordinate in `A`), or
`(x,z)\in K` for a set `K` of pairs (`@tuplein K`: the pair is in `K`);
`x_1,\ldots,x_n\in A` binds the sequence `x` (`@seq lo hi A`). -/
def binderIn (ts : List MTok) : Option (List Codes × MT) := do
  if Math.hasAlso ts then none
  let i ← ts.findIdx? (· == .cmd w!"in")
  let pre := ts.take i
  if let some (x, _, lo, hi) := seqVars pre then
    let dom ← readFormula (ts.drop (i + 1))
    return ([x], .app (.id w!"@seq") [lo, hi, dom])
  let (pre, square) := match pre with
    | .sym 40 :: r => match r.reverse with
      | .sym 41 :: r' => (r'.reverse, true)
      | _ => (pre, false)
    | _ => (pre, false)
  -- the names: letters, Greek letters, and `\hat x` (a command that is not a name, such
  -- as an accent, never is one)
  let name0 : List MTok → Option (Codes × List MTok) := fun ts => match ts with
    -- `x_0`, `x_{k}`: a name with a subscript
    | .id n :: .sym 95 :: r =>
      let sub := match r with
        | .lb :: r' => .lb :: r'.takeWhile (· != .rb) ++ [.rb]
        | t :: _ => [t]
        | [] => []
      (subNameOf (.id n :: .sym 95 :: sub)).map (·, r.drop sub.length)
    | .id n :: r => some (n, r)
    | .cmd n :: r => match hatName (.cmd n :: r) with
      | some x => some x
      | none => if isLetterName n then some (Math.cmdKey n, r) else none
    | _ => none
  -- (with a comma between two of them: `$xy\in A$` is about the product, and introduces no letter)
  let rec names0 : Nat → List MTok → Option (List Codes)
    | 0, _ => none
    | f + 1, ts => match name0 ts with
      | some (v, []) => some [v]
      | some (v, .sym 44 :: r) => (v :: ·) <$> names0 f r
      | _ => none
  -- `0\neq v\in V`, `0<x\in A`: an element of the domain with the relation
  if !square then
    if let some (.chain c [(r, .id v)]) := readFormula pre then
      if r == .ne || r == .lt || r == .le || r == .gt || r == .ge then
        if let some dom := readFormula (ts.drop (i + 1)) then
          return ([v], .setOf (.id v) dom [.chain c [(r, .id v)]])
  let names ← names0 (pre.length + 1) pre
  let dom ← readFormula (ts.drop (i + 1))
  let dom ← if square then
      match dom with
      | .sup d (.num k) => if k == names.length then some d else none
      -- `(x,y)\in K`: a pair (a triple, …) in a set of pairs, `@tuplein K`
      | _ => if names.length ≥ 2 && names.eraseDups.length == names.length then
          some (.app (.id w!"@tuplein") [dom]) else none
    else some dom
  if names.isEmpty then none else some (names, dom)

/-- A binder written as a bound on one real variable: `c>0` is `c\in(0,\infty)`,
`x\ge a` is `x\in[a,\infty)`, `x<b` is `x\in(-\infty,b)`, and `a<x\le b` is
`x\in(a,b]`; `x\ne0` and `x\ne0,1` leave out values (`Math.otherThan`). -/
def boundOf (m : MT) : Option (List Codes × MT) := do
  let inf : MT := .id w!"\\infty"
  let named : MT → Option Codes := fun m => match m with
    | .id x => some x
    | .sub (.id k) (.id i) => some (k ++ [95] ++ i)
    | .sub (.id k) (.num n) => some (k ++ [95] ++ (Nat.toDigits 10 n).map Char.toNat)
    | _ => none
  -- (not of a value that names the variable, `x\ne x^2`)
  let other (ns : List Codes) (bs : List MT) : Option (List Codes × MT) :=
    if ns.any fun n => bs.any (MT.mentions n 32) then none else some (ns, Math.otherThan bs)
  match m with
  -- `c_1,c_2>0`: the same bound on each variable
  | .tuple xs@(_ :: _ :: _) => do
    let (vs, last) ← match xs.reverse with
      | .chain v [(r, b)] :: rest => some (rest.reverse ++ [v], (r, b))
      | _ => none
    let ns ← vs.mapM named
    let (r, b) := last
    match r with
    | .gt => some (ns, .ival b inf true true)
    | .ge => some (ns, .ival b inf false true)
    | .lt => some (ns, .ival (.neg inf) b true true)
    | .le => some (ns, .ival (.neg inf) b true false)
    | .ne => other ns [b]
    | _ => none
  | .chain (.tuple vs) [(r, b)] => do
    let xs ← vs.mapM named
    if xs.length < 2 then none else
    match r with
    | .gt => some (xs, .ival b inf true true)
    | .ge => some (xs, .ival b inf false true)
    | .lt => some (xs, .ival (.neg inf) b true true)
    | .le => some (xs, .ival (.neg inf) b true false)
    | .ne => other xs [b]
    | _ => none
  | .chain v [(r, b)] =>
    -- (`$\pi<x$`, `$e<x$`: the constant is the bound of the letter)
    let isPi (m : MT) : Bool := match m with | .id n => n == w!"\\pi" | _ => false
    let isE (m : MT) : Bool := match m with | .id n => n == w!"e" | _ => false
    let far (m : MT) : Bool := match m with | .id [c] => 104 ≤ c && c ≤ 122 | .id (c :: _) => c == 92 | _ => false
    let (v, r, b) := if !((isPi v && !isPi b && (named b).isSome) || (isE v && far b)) then (v, r, b) else match r with
      | .lt => (b, .gt, v)
      | .le => (b, .ge, v)
      | .gt => (b, .lt, v)
      | .ge => (b, .le, v)
      | r => (v, r, b)
    let x ← named v
    match r with
    | .gt => some ([x], .ival b inf true true)
    | .ge => some ([x], .ival b inf false true)
    | .lt => some ([x], .ival (.neg inf) b true true)
    | .le => some ([x], .ival (.neg inf) b true false)
    | .ne => other [x] [b]
    | _ => none
  | .chain a [(r1, v), (r2, b)] =>
    let x ← named v
    if (r1 == .lt || r1 == .le) && (r2 == .lt || r2 == .le) then
      if r1 == .le && r2 == .le then some ([x], .interval a b)
      else some ([x], .ival a b (r1 == .lt) (r2 == .lt))
    else none
  | _ => none

/-- `boundOf` for the tokens of a formula. -/
def boundBinder (ts : List MTok) : Option (List Codes × MT) :=
  if Math.hasAlso ts then none else (readFormula ts).bind boundOf

/-- The same bound on several variables: `a,b>0`, `c_1,c_2\ge1`; on each term of a
sequence: `a_1,\ldots,a_n>0`. Several values that a variable does not have: `x\ne0,1`. -/
def boundBinders (ts : List MTok) : Option (List Codes × MT) := do
  if Math.hasAlso ts then none
  if let some (list, bound) := seqBound ts then
    let (x, _, lo, hi) ← seqVars list
    let (_, d) ← boundBinder (.id w!"x" :: bound)
    return ([x], .app (.id w!"@seq") [lo, hi, d])
  let parts := Math.commaParts (ts.length + 1) 0 [] ts []
  if parts.length < 2 then none else
  let values : Option (List Codes × MT) := do
    let p :: rest := parts | none
    let nums ← rest.mapM fun q => match readFormula q with
      | some (.num n) => some (MT.num n)
      | some (.neg (.num n)) => some (MT.neg (.num n))
      | _ => none
    let (vs, d) ← boundBinder p
    some (vs, Math.otherThan ((← Math.otherThanOf d) ++ nums))
  if let some r := values then return r
  let (vs, d) ← boundBinder (parts.getLast?.getD [])
  let names ← (parts.dropLast).mapM fun p => match readFormula p with
    | some (.id x) => some x
    | some (.sub (.id k) (.id i)) => some (k ++ [95] ++ i)
    | some (.sub (.id k) (.num n)) => some (k ++ [95] ++ (Nat.toDigits 10 n).map Char.toNat)
    | _ => none
  some (names ++ vs, d)

/-- `S\subseteq A`: a variable that ranges over the subsets of `A`. -/
def binderSubset (ts : List MTok) : Option (List Codes × MT) := do
  if Math.hasAlso ts then none
  let isProper (c : Codes) : Bool :=
    c == w!"subsetneq" || c == w!"subsetneqq" || c == w!"varsubsetneq" || c == w!"varsubsetneqq"
  let isSub (t : MTok) : Bool := match t with
    | .cmd c => c == w!"subseteq" || isProper c
    | _ => false
  match ts with
  | .id v :: .cmd c :: rest =>
    let proper := isProper c
    if c != w!"subseteq" && !proper then none
    let dom ← readFormula rest
    some ([v], .app (.id (if proper then w!"@psubsets" else w!"@subsets")) [dom])
  -- several of them, `A,B\subseteq X`
  | _ =>
    let k ← ts.findIdx? isSub
    let proper := match ts[k]? with | some (.cmd c) => isProper c | _ => false
    let parts := Math.commaParts (k + 1) 0 [] (ts.take k) []
    if parts.length < 2 then none
    let names ← parts.mapM fun p => match p with
      | [.id x] => some x
      | _ => none
    let dom ← readFormula (ts.drop (k + 1))
    some (names, .app (.id (if proper then w!"@psubsets" else w!"@subsets")) [dom])

/-- The variable of a noun phrase with its domain or bound (`an integer $n\ge2$`): `x\in A`, or
a bound on one variable (`c>0`) or several (`a,b>0`). The noun says what they are. -/
def nounMath (ts : List MTok) : Option (List Codes × MT) :=
  binderIn ts <|> boundBinder ts <|> boundBinders ts <|> binderSubset ts

/-- The domain of a letter that is bound without one (`there is $x$ such that …`, `Let $\gamma$
be fixed.`): the real numbers. Of an index letter nothing says what it is (`Math.aloneIssue`). The mark
tells that the text gives no domain. -/
def bareDomain (v : Codes) : MT :=
  Math.alone (if Math.isIndexLetter v then Math.unstatedReals else .id w!"\\mathbb{R}")

/-- `$x$`, `$i,j$`: letters alone. -/
def lettersAlone (ts : List MTok) : Option (List Codes) :=
  match ((Math.commaParts (ts.length + 1) 0 [] ts []).filter (!·.isEmpty)).mapM (fun (p : List MTok) => match p with
    | [.id v] => some v
    | [.cmd g] => if isLetterName g then some (Math.cmdKey g) else none
    | _ => none) with
  | some [] => none
  | r => r

/-- The binder of letters alone, `for all $x$`, `for every $i,j$`: all of them indices, or none. -/
def bareBinder (ts : List MTok) : Option (List Codes × MT) := do
  let vs ← lettersAlone ts
  let v ← vs.head?
  if vs.eraseDups.length != vs.length || (vs.any Math.isIndexLetter && !vs.all Math.isIndexLetter) then none
  some (vs, bareDomain v)

/-- Letters that one gives to objects of one kind: neighbours in the alphabet (`x,y`, `u,w`), two Greek letters, one letter with marks
or subscripts (`x,x'`). -/
def besideLetters (v w : Codes) : Bool :=
  let (a, b) := (Math.markBase v, Math.markBase w)
  let near (c d : Nat) : Bool := (c ≤ d + 2 && d ≤ c + 2) && ((c < 97) == (d < 97))
  a == b || match a, b with
    | [c], [d] => near c d
    | c :: _, d :: _ => c == 92 && d == 92
    | _, _ => false

/-- `$x$ and $y\in A$` after `for all`: the words do not say whether `x` lies in `A` too (`Math.shared`). The letter `y`; `none` for
letters of different kinds (`$x$ and $t\in[0,1]$`), where `x` has no domain. -/
def sharedSet (ts : List MTok) (r : List Chunk) : Option Codes :=
  match lettersAlone ts, r with
  | some [v], .w a :: .m us :: _ =>
    if a == w!"and" && us.contains (.cmd w!"in") then (binderIn us).bind fun (ws, _) => ws.find? (besideLetters v) else none
  | _, _ => none

/-- A binder: `x\in A`, or a bound on one variable (`c>0`, `n\ge2`) or several (`a,b>0`). A
bound alone does not say what the letter is, and is marked so (`Math.alone`; on the terms of
a sequence, `a_1,\ldots,a_n>0`, the bound on a term). -/
def binderMath (ts : List MTok) : Option (List Codes × MT) :=
  binderIn ts <|> (boundBinder ts <|> boundBinders ts).map (fun (vs, d) => (vs, match d with
    | .app (.id s) [lo, hi, d'] => if s == w!"@seq" then .app (.id s) [lo, hi, Math.alone d'] else Math.alone d
    | _ => Math.alone d)) <|> binderSubset ts

/-- The part of a display after its last top-level `\quad` or `\qquad`: `(head, tail)`. -/
def lastQuad : Nat → Int → List MTok → List MTok → Option (List MTok × List MTok) →
    Option (List MTok × List MTok)
  | 0, _, _, _, best => best
  | _ + 1, _, _, [], best => best
  | f + 1, d, acc, t :: ts, best =>
    let d' : Int := match t with
      | .lb | .setl | .sym 40 | .sym 91 | .begin _ => d + 1
      | .rb | .setr | .sym 41 | .sym 93 | .finish _ => d - 1
      | _ => d
    let best := if d == 0 && (t == .cmd w!"qquad" || t == .cmd w!"quad") then some (acc.reverse, ts) else best
    lastQuad f d' (t :: acc) ts best

/-- The inside of parentheses around all of `ts` (`(a)+(b)` is not one group). -/
def parenInside (ts : List MTok) : Option (List MTok) :=
  match ts with
  | .sym 40 :: r =>
    match r.reverse with
    | .sym 41 :: r' =>
      let inner := r'.reverse
      let (d, ok) := inner.foldl (fun (acc : Int × Bool) t =>
        let d := match t with | .sym 40 => acc.1 + 1 | .sym 41 => acc.1 - 1 | _ => acc.1
        (d, acc.2 && 0 ≤ d)) (0, true)
      if ok && d == 0 then some inner else none
    | _ => none
  | _ => none

/-- The words of the `\text{…}` tokens at the start of `ts`. -/
def textWords : List MTok → List Codes × List MTok
  | .text w :: ts => let (ws, r) := textWords ts; (lower w :: ws, r)
  | ts => ([], ts)

/-- The last word of the noun phrase of `$A$ contains a unit`, which is read as `unit of $A$` where that says the same (`Compile.withinNP`). -/
def withinMark : Codes := w!"@within"

/-- The parts of `(p\in\mathbb Z,\ q\ge Q)` after a display formula, around its formula
`body`: a part binds its variables (`p\in A`, `q\ge Q`), unless one of them is already
bound in the parentheses; then it is a condition (`q\ge Q(\nu)` after `q\in\mathbb Z`). -/
def condParts : List Codes → List (List MTok) → MT → Option MT
  | _, [], body => some body
  | bound, p :: ps, body =>
    match binderMath p with
    | some (vs, dom) =>
      if vs.any bound.contains then do
        let c ← readFormula p
        some (.limp c (← condParts bound ps body))
      else do
        some (.quant true vs dom (← condParts (bound ++ vs) ps body))
    | none => do
      let c ← readFormula p
      some (.limp c (← condParts bound ps body))

/-- A display formula with what is written after it: binders and conditions in
parentheses (`\qquad(p\in\mathbb Z,\ q\ge Q)`), or in words (`\qquad\text{for every
}x\in A`, `\qquad\text{if }x>0`), read into the formula; and a noun-phrase binder
(`\qquad\text{for every integer }k\ge1`) for the clause, as `for every NP` after it. -/
def displayParts (ts : List MTok) : Option (MT × Option (List Chunk)) :=
  let ts' := match ts.reverse with
    | .sym 44 :: r | .sym 46 :: r | .sym 59 :: r => r.reverse
    | _ => ts
  let plain : Option (MT × Option (List Chunk)) := (readDisplay ts).map (·, none)
  -- `φ,\qquad\text{hence}\qquad ψ` (`so`, `thus`, `and`): both formulas
  let hence : Option (MT × Option (List Chunk)) := do
    let rec split : Nat → Int → List MTok → List MTok → Option (List MTok × List MTok)
      | 0, _, _, _ => none
      | _ + 1, _, _, [] => none
      | f + 1, d, acc, t :: rest =>
        let d' : Int := match t with
          | .lb | .setl | .sym 40 | .sym 91 | .begin _ => d + 1
          | .rb | .setr | .sym 41 | .sym 93 | .finish _ => d - 1
          | _ => d
        match t, rest with
        | .cmd q1, .text w :: .cmd q2 :: r =>
          if d == 0 && (q1 == w!"qquad" || q1 == w!"quad") && (q2 == w!"qquad" || q2 == w!"quad") &&
              [w!"hence", w!"so", w!"thus", w!"and", w!"therefore"].contains (lower w) then
            some (acc.reverse, r)
          else split f d' (t :: acc) rest
        | _, _ => split f d' (t :: acc) rest
    let (a, b) ← split (ts'.length + 1) 0 [] ts'
    let a := match a.reverse with
      | .sym 44 :: r => r.reverse
      | _ => a
    let ma ← readDisplay a
    let mb ← readDisplay b
    some (.conj [ma, mb], none)
  if hence.isSome then hence else
  match lastQuad (ts'.length + 1) 0 [] ts' none with
  | none => plain
  | some (head, tail) =>
    let head := match head.reverse with
      | .sym 44 :: r => r.reverse
      | _ => head
    -- (the binders and conditions after a display, part by part; `x,y\in A` is one binder)
    let sideOf (inner : List MTok) (body : MT) : Option MT :=
      match binderMath inner with
      | some (vs, dom) => some (.quant true vs dom body)
      | none =>
        let parts := (Math.commaParts (inner.length + 1) 0 [] inner []).filter (!·.isEmpty)
        condParts [] parts body
    match parenInside tail with
    | some inner => do
      -- (a formula in parentheses after a display is never a further claim)
      let body ← readDisplay head
      some (← sideOf inner body, none)
    | none =>
      match textWords tail with
      | ([], _) =>
        -- `φ,\qquad\forall x\in A`: the binder of the formula
        match tail.head?.bind (fun t => match t with | .cmd q => if isLetterName q then none else some q | _ => none) with
        | some q =>
          if q == w!"forall" then (do
            let body ← readDisplay head
            let (vs, dom) ← binderMath (tail.drop 1)
            some (.quant true vs dom body, none)) <|> plain
          else plain
        | none =>
          -- `φ,\qquad x\in A` (`x,y\in A`; `x\in A,\ y\in B`): the binders of the formula. A
          -- bound alone, `φ,\qquad x>0`, is its binder where `x` is not bound: where it is,
          -- the display has two formulas (`a\le b,\qquad b\le c`), as it is read first
          let parts := (Math.commaParts (tail.length + 1) 0 [] tail []).filter (!·.isEmpty)
          let whole := (binderMath tail).isSome
          -- (the formula is a statement: a map with its domain, `u\mapsto e,\qquad u\in D`, is
          -- read as it was)
          let statement (m : MT) : Bool := match m with
            | .chain _ rs => !rs.isEmpty
            | .land _ _ | .lor _ _ | .limp _ _ | .liff _ _ | .lnot _ | .quant .. => true
            | _ => false
          let isIn (p : List MTok) : Bool := p.any (· == .cmd w!"in") && (binderMath p).isSome
          let side : Option MT := (readDisplay head).bind fun b => if statement b then sideOf tail b else none
          -- (`a>0,\qquad b>0`: the first formula does not name `b`, and the second one is not its range)
          let vs : List Codes := ((binderMath tail).map (·.1)).getD ((parts.filterMap binderMath).flatMap (·.1))
          let apart : Bool := !vs.isEmpty && !vs.any (·.contains 95) && (readDisplay head).any fun b => !vs.any fun v => MT.mentions v 64 b
          if tail.isEmpty || apart then plain
          -- (a membership after the formula is its binder)
          else if (whole && tail.any (· == .cmd w!"in")) || (!whole && !parts.isEmpty && parts.all isIn) then
            match side with
            | some sd => some (sd, none)
            | none => plain
          else if whole || (!parts.isEmpty && parts.all fun p => (binderMath p).isSome) then
            match side, plain with
            | some sd, some (pl, _) => some (.app (.id w!"@either") [pl, sd], none)
            | some sd, none => some (sd, none)
            | none, pl => pl
          else plain
      | (w :: ws, r) =>
        if r.isEmpty then plain
        -- `φ\qquad\text{as }n\to\infty`: as `$φ$ as $n\to\infty$`
        else if w == w!"as" && ws.isEmpty then (asLimitMT head r).map (·, none)
        else if w == w!"if" || w == w!"whenever" || w == w!"when" then do
          if !ws.isEmpty then none else
          let body ← readDisplay head
          let c ← readFormula r
          -- (a condition that binds its letter where the letter is not bound: `φ\quad\text{if
          -- }x\in A`)
          match binderMath r with
          | some (vs, dom) => some (.app (.id w!"@either") [.limp c body, .quant true vs dom body], none)
          | none => some (.limp c body, none)
        else if w == w!"for" then do
          let body ← readDisplay head
          let ws ← match ws with
            | q :: rest =>
              if q == w!"every" || q == w!"all" || q == w!"each" || q == w!"any" then some rest
              -- (`for some`: not a binder of every element)
              else if q == w!"some" then none else some ws
            | [] => some []
          if ws.isEmpty then do
            let (vs, dom) ← binderMath r
            some (.quant true vs dom body, none)
          else some (body, some (ws.map Chunk.w ++ [Chunk.m r]))
        else plain

def display (cs : List Chunk) : Option (MT × List Codes × List Chunk) :=
  match cs with
  | .d ts ls :: rest => do
    let (m, np) ← displayParts ts
    -- (a noun-phrase binder belongs to a clause: `displayClause`)
    if np.isSome then none else some (m, ls, rest)
  | _ => none

/-- Words until (not including) a stop word; fails if a non-word chunk occurs. -/
def wordsUntil (stop : List Codes) : Nat → List Chunk → List Codes → Option (List Codes × List Chunk)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | f + 1, .w v :: cs, acc =>
    if stop.contains v then some (acc.reverse, .w v :: cs) else wordsUntil stop f cs (v :: acc)
  | _, _, _ => none

/-- Chunks until a stop word at top level (words and formulas allowed). -/
def chunksUntil (stop : List Codes) : List Chunk → List Chunk → Option (List Chunk × List Chunk)
  | [], _ => none
  | .w v :: cs, acc =>
    if stop.contains v then some (acc.reverse, .w v :: cs) else chunksUntil stop cs (.w v :: acc)
  | c :: cs, acc =>
    match c with
    | .m _ | .p 45 => chunksUntil stop cs (c :: acc)
    | _ => none

/-- `chunksUntil` past a relative clause: the verb of `that is not prime`, `which has`, is
not the sentence's. -/
def chunksUntilV (stop : List Codes) : List Chunk → List Chunk → Option (List Chunk × List Chunk)
  | [], _ => none
  | .w v :: cs, acc =>
    let rel := match acc with | .w t :: _ => t == w!"that" || t == w!"which" | _ => false
    if stop.contains v && !rel then some (acc.reverse, .w v :: cs) else chunksUntilV stop cs (.w v :: acc)
  | c :: cs, acc =>
    match c with
    | .m _ | .p 45 => chunksUntilV stop cs (c :: acc)
    | _ => none

/-- Adjectives that take an object with a preposition: `coprime to $n$`, `divisible by $p$`. -/
def objectAdjectives : List Codes :=
  [w!"coprime", w!"prime", w!"divisible", w!"congruent", w!"equal", w!"equivalent", w!"orthogonal", w!"perpendicular",
   w!"parallel", w!"adjacent", w!"incident", w!"isomorphic", w!"homeomorphic", w!"homotopic", w!"conjugate", w!"similar",
   w!"proportional", w!"disjoint", w!"independent", w!"distinct", w!"different", w!"comparable", w!"tangent", w!"close",
   w!"associated", w!"bounded", w!"dominated", w!"contained", w!"invariant", w!"supported", w!"generated", w!"defined"]

/-- The place in the words of a noun phrase where an adjective with its object begins (`integer
coprime to`, `integer not divisible by`, `integer relatively prime to`: before `coprime`, `not`,
`relatively`). The variable of the phrase stands before it, `integer $a$ coprime to $n$`: it is the
variable of the noun, and what comes after it is said of it. -/
def objectAt (ws : List Chunk) : Option Nat := do
  let word (i : Nat) : Codes := match (ws[i]? : Option Chunk) with | some (.w w) => w | _ => []
  let i ← (List.range ws.length).find? fun i => i > 0 && objectAdjectives.contains (word i) &&
    [w!"to", w!"by", w!"from", w!"with", w!"in", w!"under", w!"on", w!"modulo"].contains (word (i + 1))
  let i := if [w!"not", w!"relatively", w!"mutually", w!"linearly"].contains (word (i - 1)) then i - 1 else i
  let i := if word (i - 1) == w!"not" then i - 1 else i
  if i == 0 then none else some i

/-- Words that begin a noun phrase inside another one. -/
def innerArticles : List Codes := [w!"a", w!"an", w!"the", w!"some", w!"any", w!"every", w!"each", w!"its", w!"their", w!"both", w!"two", w!"three"]

/-- Whether the place `i` of a noun phrase is inside another noun phrase that begins there: `$n$` in `divisor of an integer $n$` is the letter of the
integer, and the divisor has none. -/
def insideArticle (np : List Chunk) (i : Nat) : Bool := ((np.take i).drop 1).any fun c => match c with
  | .w w => innerArticles.contains w
  | _ => false

/-- The place of the letter of a noun phrase with another one inside it, behind its own words: `divisor | of an integer $n$ greater than $1$`, `set |
that has a smallest element`, `integer | not divisible by a prime`. `none`: there is no other one, or a formula stands before it. -/
def beforeInner (np : List Chunk) : Option Nat := do
  let j ← (List.range np.length).find? fun j => j > 1 && insideArticle np (j + 1)
  let front := np.take j
  let word (i : Nat) : Codes := match (front[i]? : Option Chunk) with | some (.w w) => w | _ => []
  -- (the formula of an adjective is among the words, `$p$-subgroup`)
  if (List.range j).any fun i => match (front[i]? : Option Chunk) with
    | some (.w _) | some (.p 45) => false
    | some (.m _) => !(match (front[i + 1]? : Option Chunk) with | some (.p 45) => true | _ => false)
    | _ => true then none
  let ends : List Codes := [w!"of", w!"in", w!"on", w!"over", w!"to", w!"from", w!"with", w!"at", w!"by", w!"for", w!"containing", w!"modulo",
    w!"dividing", w!"divisible", w!"through", w!"between", w!"without", w!"such", w!"whose", w!"satisfying", w!"that", w!"which", w!"greater", w!"less",
    w!"larger", w!"smaller"]
  let last := word (j - 1)
  let i ← (List.range j).find? fun i => i > 0 && (ends.contains (word i) ||
    (i + 1 == j && last.length > 4 && last.drop (last.length - 3) == w!"ing"))
  match objectAt front with
  | some k => some (min i k)
  | none => some i

/-- A new variable for a noun phrase without another one inside it: before its relative clause
(`integer $x$ that is not prime`), or at its end. -/
def withVarIn (np : List Chunk) (v : Codes) : List Chunk :=
  -- (`integer $x$ greater than $1$ that is …`: before a comparison)
  let cmpAt := (List.range np.length).find? fun i => match (np[i]? : Option Chunk), (np[i + 1]? : Option Chunk) with
    | some (.w c), some (.w t) => t == w!"than" && [w!"greater", w!"less", w!"larger", w!"smaller"].contains c
    | _, _ => false
  match cmpAt <|> objectAt (np.takeWhile fun c => match c with | .w _ | .p 45 => true | _ => false) with
  | some i => if i == 0 then np ++ [.m [.id v]] else np.take i ++ [.m [.id v]] ++ np.drop i
  | none =>
  -- (a relative clause with any verb, `real number $x$ that dominates $2$`; a word on `-ing`
  -- with its object after the noun, `real number $x$ dominating $2$`)
  match (List.range np.length).find? (fun i => match (np[i]? : Option Chunk), (np[i + 1]? : Option Chunk) with
      | some (.w t), some (.w a) => (t == w!"that" || t == w!"which") && a != w!"the" && a != w!"a" && a != w!"an"
      | some (.w t), some (.m _) => i > 0 && t.length > 4 && t.drop (t.length - 3) == w!"ing" && t != w!"containing" &&
          t != w!"dividing" && t != w!"satisfying" &&
          (np.take i).all (fun c => match c with | .w _ | .p 45 => true | _ => false)
      | _, _ => false) with
  | some i => if i == 0 then np ++ [.m [.id v]] else np.take i ++ [.m [.id v]] ++ np.drop i
  | none =>
    -- (`subgroup $x$ of $G$ containing $g$`: after the noun's words, before its complements,
    -- when a formula follows them)
    let takers := [w!"of", w!"in", w!"on", w!"over", w!"to", w!"from", w!"with", w!"at", w!"by", w!"for", w!"containing",
      w!"modulo", w!"dividing", w!"divisible", w!"through", w!"between", w!"without", w!"such", w!"whose", w!"satisfying"]
    match np.findIdx? (fun c => match c with | .w w => takers.contains w | _ => false) with
    | some k =>
      -- (the formula of an adjective is among the noun's words: `$\tau$-open subset $x$ of $X$`)
      let nounWords := (List.range k).all fun i => match (np[i]? : Option Chunk) with
        | some (.w _) | some (.p 45) => true
        | some (.m _) => (match (np[i + 1]? : Option Chunk) with | some (.p 45) => true | _ => false)
        | _ => false
      if k > 0 && nounWords &&
          (np.drop k).any (fun c => match c with | .m _ => true | _ => false) then
        np.take k ++ [.m [.id v]] ++ np.drop k
      else np ++ [.m [.id v]]
    | none => np ++ [.m [.id v]]

/-- A new variable for a noun phrase: behind its own words, and before the objects inside it (`divisor $x$ of an integer $n$ greater than $1$`). -/
def withVarAt (np : List Chunk) (v : Codes) : List Chunk :=
  match beforeInner np with
  | some i => np.take i ++ [.m [.id v]] ++ np.drop i
  | none => withVarIn np v

/-- Citations: `Lemma~\ref{l}`, `Theorem~\ref{l}`, `Claim~\ref{l}`, `\eqref{l}`, `\cref{l}`. -/
def cite : List Chunk → Option (Codes × List Chunk)
  | .r .eqref l :: cs => some (l, cs)
  | .w v :: .r .ref l :: cs =>
    if [w!"lemma", w!"theorem", w!"corollary", w!"proposition", w!"equation", w!"section", w!"claim",
        w!"fact", w!"observation", w!"definition", w!"remark"].contains v then
      -- (a section is cited as `§l`: it names no result, and gives no premises)
      let l := if v == w!"section" then [167] ++ l else l
      -- (an item of it: `Section~\ref{s}~(d)`)
      match cs with
      | .p 40 :: .w i :: .p 41 :: r => if i.length ≤ 4 then some (l, r) else some (l, cs)
      | _ => some (l, cs)
    else none
  | _ => none

def isEnd : List Chunk → Bool
  | [.p 46] => true
  | _ => false

/-- Words with which a sentence does not claim what stands after them: a negation, an aim, a wish, a doubt, the judgement that an argument is wrong, an
assumption (`This does not show that $x>2$.`, `The naive argument would give $x>2$.`). -/
def wWithheld : List Codes :=
  [w!"not", w!"cannot", w!"no", w!"none", w!"nothing", w!"nobody", w!"nowhere", w!"neither", w!"nor", w!"never", w!"hardly", w!"scarcely", w!"barely",
   w!"rarely", w!"seldom", w!"little", w!"almost", w!"nearly", w!"partly", w!"partially", w!"could", w!"may", w!"might", w!"must", w!"should", w!"would",
   w!"ought", w!"need", w!"needs", w!"do", w!"does", w!"did", w!"fail", w!"fails", w!"failed", w!"failing", w!"hope", w!"hopes", w!"hoped", w!"hoping",
   w!"want", w!"wants", w!"wanted", w!"wanting", w!"wish", w!"wishes", w!"wished", w!"wishing", w!"try", w!"tries", w!"tried", w!"trying", w!"attempt",
   w!"attempts", w!"attempted", w!"attempting", w!"aim", w!"aims", w!"aimed", w!"aiming", w!"goal", w!"goals", w!"seek", w!"seeks", w!"seeking",
   w!"expect", w!"expects", w!"expecting", w!"believe", w!"believes", w!"believing", w!"conjecture", w!"conjectures", w!"conjecturally", w!"guess",
   w!"perhaps", w!"possibly", w!"maybe", w!"presumably", w!"probably", w!"supposedly", w!"seemingly", w!"seem", w!"seems", w!"appear", w!"appears",
   w!"apparently", w!"unclear", w!"doubtful", w!"unlikely", w!"whether", w!"wrong", w!"wrongly", w!"false", w!"falsely", w!"incorrect", w!"incorrectly",
   w!"naive", w!"naively", w!"flawed", w!"erroneous", w!"erroneously", w!"fallacious", w!"invalid", w!"heuristic", w!"heuristics", w!"heuristically",
   w!"informal", w!"informally", w!"unless", w!"if", w!"when", w!"whenever", w!"provided", w!"suppose", w!"supposing", w!"assume", w!"assuming",
   w!"otherwise", w!"until", w!"let"]

/-- Whether one of the words withholds the claim after them (`wWithheld`), or is `few` alone (`Few arguments show that`; not `A few steps show that`). -/
def withholds (ws : List Codes) : Bool :=
  ws.any wWithheld.contains ||
    ((([] : Codes) :: ws).zip ws).any fun (a, b) => b == w!"few" && ![w!"a", w!"the", w!"these"].contains a

/-- Whether the words `ws` in front of `, that is, $r$` (with its commas) speak of a statement that they do not claim, and `$r$` says this statement again: an aim (`It suffices to
show that $x>2$, that is, $x-2>0$.`, `Our goal is $x>2$, that is, …`), or a denial or a doubt in front of `that` (`This does not show that $x>2$, that is, …`). Not a statement with
`not` itself (`$x$ is not small, that is, $x>5$`), and not `It is not hard to see that …`. -/
def withholdsRestated (ws : List Codes) : Bool :=
  let proves : List Codes := [w!"show", w!"prove", w!"establish", w!"verify", w!"check", w!"demonstrate", w!"see", w!"find", w!"ensure", w!"exclude", w!"estimate",
    w!"bound", w!"deduce", w!"derive", w!"conclude", w!"obtain", w!"compare", w!"consider"]
  let ws := ws.filter (· != w!"only")
  let pairs := ws.zip (ws.drop 1)
  let triples := pairs.zip (ws.drop 2)
  -- (the words behind the last comma)
  let clause (ws : List Codes) : List Codes := (ws.reverse.takeWhile (· != [44])).reverse
  -- (`We have to show that …`, where the grammar has read `We have` already; not `To see this, note that …`)
  let toProve : Bool := match clause ws with
    | a :: b :: _ => a == w!"to" && proves.contains b
    | _ => false
  let aims : Bool := toProve || (clause ws).contains w!"whether" || ws.any [w!"suffices", w!"suffice", w!"goal", w!"goals", w!"aim", w!"aims", w!"purpose", w!"objective", w!"want", w!"wants", w!"wish", w!"hope",
      w!"seek", w!"intend"].contains ||
    pairs.any (fun (a, b) => (b == w!"to" && [w!"enough", w!"sufficient", w!"remains", w!"remain", w!"try", w!"tries", w!"plan"].contains a) ||
      ([w!"must", w!"should", w!"could", w!"would", w!"might", w!"may"].contains a && proves.contains b)) ||
    -- (`what is left to show`; not `from left to right`)
    triples.any fun ((a, b), c) => b == w!"to" && [w!"have", w!"has", w!"had", w!"need", w!"needs", w!"ought", w!"able", w!"how", w!"left"].contains a && proves.contains c
  -- (the words of its clause before the last `that` which is not the one of `such that`)
  let front : List Codes := match ((ws.zip (([] : Codes) :: ws)).zipIdx.filter fun ((w, before), _) => w == w!"that" && before != w!"such").getLast? with
    | some (_, i) => clause (ws.take i)
    | none => []
  let said : List Codes := [w!"hard", w!"difficult", w!"surprising", w!"doubt", w!"surprise"]
  let spoken : List Codes := [w!"if", w!"when", w!"whenever", w!"provided", w!"suppose", w!"supposing", w!"assume", w!"assuming", w!"otherwise", w!"until", w!"let", w!"unless", w!"do", w!"does",
    w!"did", w!"must", w!"almost", w!"nearly"]
  let denies : Bool := (front.zip (front.drop 1 ++ [[]])).any fun (a, b) => wWithheld.contains a && !spoken.contains a && !said.contains b
  aims || denies

/-- Words that state a contradiction. -/
def wAbsurd : List Codes :=
  [w!"contradiction", w!"contradictions", w!"contradicts", w!"contradict", w!"contradicting", w!"contradictory", w!"absurd", w!"absurdity",
   w!"impossible", w!"impossibility"]

/-- Whether the words state a contradiction, `This is absurd, so $x<1$.`, `This cannot happen, so $x<1$.`: they are no reason that a reader may leave out.
The contradiction ends an assumption, and what follows is said without it. -/
def refutes (ws : List Codes) : Bool :=
  ws.any wAbsurd.contains || (ws.zip (ws.drop 1)).any fun (a, b) =>
    (a == w!"cannot" && [w!"happen", w!"occur", w!"exist"].contains b) || (a == w!"not" && [w!"possible", w!"happen", w!"occur"].contains b)

/-- Words that settle a case, `For $x>2$ we are done, so $x\le2$.`: what follows them is about the other cases, and that is an assumption which the
sentence does not state. `front`: the words stand behind a binder or a condition. -/
def settles (front : Bool) (ws : List Codes) : Bool :=
  let stated : List Codes := [w!"claim", w!"claims", w!"statement", w!"statements", w!"assertion", w!"conclusion", w!"theorem", w!"lemma",
    w!"proposition", w!"corollary", w!"result", w!"inequality", w!"identity", w!"equality", w!"estimate", w!"bound"]
  ws.any [w!"done", w!"finished", w!"settled", w!"trivial", w!"trivially", w!"nothing"].contains ||
    ((front || ws.any [w!"case", w!"cases", w!"for"].contains) &&
      (ws.any [w!"clear", w!"obvious", w!"immediate", w!"evident", w!"easy", w!"known", w!"proved", w!"proven", w!"shown"].contains ||
        (ws.zip (ws.drop 1)).any fun (a, b) => stated.contains a && [w!"is", w!"are", w!"holds", w!"hold", w!"follows", w!"follow"].contains b))

/-- The words among the chunks. -/
def spokenWords (cs : List Chunk) : List Codes := cs.filterMap fun c => match c with | .w w => some w | _ => none

/-- Words, and formulas that state nothing (no relation: `$(U_i,V_i)$`, `$t\mapsto1-t$`), at the
start of `cs`: a reason or a description in words. The number of words, and the rest. A word that states a contradiction is none of them
(`By contradiction, $x<1$.`). -/
def reasonSpan (cs : List Chunk) : Nat × List Chunk :=
  let part := cs.takeWhile fun c => match c with
    | .w w => ![w!"give", w!"gives", w!"yields"].contains w && !wAbsurd.contains w
    | .p 45 | .p 39 => true
    | .m ts => match readFormula ts with
      | some (.chain _ _) | some (.land _ _) | some (.lor _ _) | some (.limp _ _) | some (.liff _ _)
      | some (.lnot _) | some (.quant ..) => false
      | _ => true
    | _ => false
  ((part.filter fun c => match c with | .w _ => true | _ => false).length, cs.drop part.length)

/-- A chunk of a description in words: a word, a hyphen, an apostrophe, or a formula that
states nothing (no relation: `$q_t$`, `$\min\{t,1-t\}$`). -/
def descChunk : Chunk → Bool
  | .w _ | .p 45 | .p 39 => true
  | .m ts => match readFormula ts with
    | some (.chain _ _) | some (.land _ _) | some (.lor _ _) | some (.limp _ _) | some (.liff _ _)
    | some (.lnot _) | some (.quant ..) | none => false
    | _ => true
  | _ => false

/-- Words of a condition, an assumption or a quantifier: what they stand in is no description that a reader may leave out (`If there is an odd divisor
of $n$, then $n^2$ is odd, so …`). -/
def statesSomething (w : Codes) : Bool :=
  [w!"if", w!"when", w!"whenever", w!"unless", w!"provided", w!"suppose", w!"assume", w!"assuming", w!"let", w!"every", w!"each", w!"any",
    w!"all", w!"some", w!"no", w!"none", w!"both", w!"neither", w!"either", w!"exactly", w!"infinitely", w!"finitely", w!"exists", w!"exist", w!"there",
    w!"then", w!"iff"].contains w

/-- `the function $q_t$ takes the values $1$, $0$, and $-1$ on …, so CLAUSES`: a description in
words (with formulas that state nothing, and commas) before `, so`, which asserts nothing, as a
reason in words. The chunks after `so`. Not words that state a contradiction (`refutes`) or settle a case (`settles`); `front`: whether the words stand
behind a binder. -/
def descSo (cs : List Chunk) (front : Bool := false) : Option (List Chunk) :=
  match cs with
  | .w _ :: _ => (go 64 cs 0).bind fun r =>
    let ws := spokenWords (cs.take (cs.length - r.length))
    if refutes ws || settles front ws then none else some r
  | _ => none
where
  go : Nat → List Chunk → Nat → Option (List Chunk)
    | 0, _, _ => none
    | f + 1, cs, n => match cs with
      | .p 44 :: .w s :: r =>
        if statesSomething s then none else
        -- (`, so that, by CITE, …`: the words `that` and the comma are part of `so`)
        let r := if s == w!"so" then optPunct 44 ((kw [w!"that"] r).getD r) else r
        if s == w!"so" then (if n ≥ 3 then some r else none) else go f (.w s :: r) n
      | .p 44 :: r => go f r n
      | c :: r => if descChunk c && !(match c with | .w w => statesSomething w | _ => false) then go f r (match c with | .w _ => n + 1 | _ => n) else none
      | [] => none

/-- Words (a description, as in a reason) and then a citation: `the equality in the proof of
Theorem~\ref{t}`. The number of words before the citation, the citation, and the rest. -/
def wordsCite : Nat → List Chunk → Nat → Option (Nat × Codes × List Chunk)
  | 0, _, _ => none
  | f + 1, cs, n =>
    match cite cs with
    | some (l, r) => some (n, l, r)
    | none => match cs with
      | c :: r => if descChunk c then wordsCite f r (match c with | .w _ => n + 1 | _ => n) else none
      | [] => none

/-- A subject in words, `the …` (with formulas that state nothing), and then the words `stop`:
the chunks after them. -/
def wordsThen (stop : List Codes) (cs : List Chunk) : Option (List Chunk) :=
  match cs with
  | .w t :: _ => if t != w!"the" then none else go 32 cs 0
  | _ => none
where
  go : Nat → List Chunk → Nat → Option (List Chunk)
    | 0, _, _ => none
    | f + 1, cs, n =>
      match kw stop cs with
      | some r => if n ≥ 2 then some r else none
      | none => match cs with
        | c :: r => if descChunk c && !(match c with | .w w => wWithheld.contains w | _ => false) then go f r (match c with | .w _ => n + 1 | _ => n) else none
        | [] => none

/-- Words that a sentence may have beside its subject and its verb, and that change nothing: `We now show that`, `This clearly shows that`. -/
def wAside : List Codes :=
  [w!"now", w!"next", w!"first", w!"firstly", w!"then", w!"also", w!"finally", w!"lastly", w!"here", w!"further", w!"furthermore", w!"moreover", w!"hence",
   w!"thus", w!"therefore", w!"thereby", w!"consequently", w!"again", w!"indeed", w!"clearly", w!"easily", w!"directly", w!"immediately", w!"readily",
   w!"already", w!"actually", w!"together", w!"similarly", w!"likewise", w!"below", w!"briefly", w!"however", w!"nevertheless", w!"instead"]

/-- The subjects without a noun that claim what follows `show that`: the authors, or the text before. -/
def wShowers : List (List Codes) :=
  [[w!"we"], [w!"one"], [w!"i"], [w!"let", w!"us"], [w!"we", w!"will"], [w!"we", w!"shall"], [w!"we", w!"can"], [w!"one", w!"can"], [w!"this"],
   [w!"these"], [w!"it"], [w!"they"], [w!"the", w!"above"], [w!"the", w!"following"], [w!"the", w!"latter"], [w!"the", w!"former"],
   [w!"the", w!"foregoing"]]

/-- Nouns for what shows a statement: `A direct computation shows that`, `The next lemma shows that`. -/
def wShowing : List Codes :=
  [w!"argument", w!"arguments", w!"proof", w!"proofs", w!"computation", w!"computations", w!"calculation", w!"calculations", w!"calculus", w!"algebra",
   w!"analysis", w!"arithmetic", w!"induction", w!"integration", w!"differentiation", w!"multiplication", w!"comparison", w!"comparisons", w!"inspection",
   w!"check", w!"evaluation", w!"manipulation", w!"manipulations", w!"optimization", w!"minimization", w!"maximization", w!"lemma", w!"lemmas", w!"theorem",
   w!"theorems", w!"proposition", w!"propositions", w!"corollary", w!"corollaries", w!"claim", w!"claims", w!"result", w!"results", w!"fact", w!"facts",
   w!"example", w!"examples", w!"counterexample", w!"counterexamples", w!"identity", w!"identities", w!"equality", w!"equalities", w!"inequality",
   w!"inequalities", w!"equation", w!"equations", w!"estimate", w!"estimates", w!"bound", w!"bounds", w!"formula", w!"formulas", w!"formulae", w!"relation",
   w!"relations", w!"observation", w!"observations", w!"remark", w!"remarks", w!"discussion", w!"construction", w!"constructions", w!"reasoning",
   w!"consideration", w!"considerations", w!"derivation", w!"derivations", w!"statement", w!"statements", w!"assumption", w!"assumptions", w!"hypothesis",
   w!"hypotheses", w!"condition", w!"conditions", w!"definition", w!"definitions", w!"step", w!"steps", w!"method", w!"trick", w!"approach",
   w!"symmetry", w!"duality", w!"continuity", w!"monotonicity", w!"convexity", w!"concavity", w!"linearity", w!"compactness", w!"reciprocity",
   w!"representation", w!"representations", w!"decomposition", w!"expansion", w!"expansions", w!"reduction", w!"substitution", w!"transformation",
   w!"reflection", w!"change", w!"choice", w!"application", w!"test", w!"criterion", w!"principle", w!"rule", w!"law", w!"property", w!"properties",
   w!"diagram", w!"table", w!"figure", w!"above", w!"following", w!"foregoing", w!"preceding"]

/-- Participles for what is done to see a statement: `Comparing the two terms in the maximum shows that`. -/
def wWorking : List Codes :=
  [w!"comparing", w!"multiplying", w!"dividing", w!"adding", w!"subtracting", w!"summing", w!"integrating", w!"differentiating", w!"expanding",
   w!"rearranging", w!"simplifying", w!"squaring", w!"combining", w!"applying", w!"using", w!"computing", w!"calculating", w!"evaluating", w!"iterating",
   w!"collecting", w!"inserting", w!"substituting", w!"averaging", w!"unfolding", w!"unwinding", w!"rewriting", w!"repeating", w!"estimating",
   w!"inspecting", w!"examining", w!"counting", w!"factoring", w!"completing", w!"conjugating", w!"inverting", w!"exchanging", w!"interchanging",
   w!"plugging", w!"solving", w!"checking", w!"taking"]

/-- Adjectives of a part of the numbers: behind `for`, they say of which numbers alone something holds. -/
def wPartial : List Codes :=
  [w!"odd", w!"even", w!"positive", w!"negative", w!"nonnegative", w!"nonpositive", w!"nonzero", w!"large", w!"small", w!"special"]

/-- Words that make of a subject a statement of its own, or say of what alone it holds: `The argument for negative numbers shows that`. -/
def wLimits : List Codes :=
  wPartial ++ [w!"for", w!"where", w!"only", w!"under", w!"case", w!"cases", w!"which", w!"that", w!"who", w!"what", w!"how", w!"why", w!"is", w!"are",
    w!"was", w!"were", w!"be", w!"been", w!"has", w!"have", w!"had"]

/-- Whether the words in front of `show that` claim what follows. They do only if they are of one of these forms (there is no end to the words that do
not: `This does not show that`, `It remains to show that`, `We would like to show that`, `It is not known how to show that`):

* the authors or the text before, `We now show that`, `This clearly shows that` (`wShowers`, with the adverbs of `wAside`);
* `By WORDS we show that`, `In this section we show that`;
* a subject that names an argument or a result (`wShowing`), or that says what is done (`wWorking`): `A direct computation shows that`, `Comparing the
  two terms in the maximum shows that`. No word of it is one of `wWithheld` or `wLimits`, and none states a contradiction. -/
def claimingFront (front : List Chunk) : Bool :=
  let ws := spokenWords front
  let core := ws.filter fun w => !wAside.contains w
  if ws.length < 2 then false
  else if wShowers.contains core && front.all (fun c => match c with | .w _ => true | _ => false) then true
  else if !front.all descChunk || withholds ws || refutes ws then false
  else
    let limited (ws : List Codes) : Bool := ws.any fun w => statesSomething w || wLimits.contains w || [w!"will", w!"shall", w!"can"].contains w
    -- what stands before `we` or `we will` at the end
    let before : Option (List Codes) := [[w!"we"], [w!"one"], [w!"we", w!"will"], [w!"we", w!"shall"], [w!"we", w!"can"], [w!"one", w!"can"]].findSome? fun t =>
      if t.length < core.length && core.drop (core.length - t.length) == t then some (core.take (core.length - t.length)) else none
    let place : List Codes := [w!"section", w!"subsection", w!"paper", w!"article", w!"note", w!"chapter", w!"part", w!"step", w!"appendix", w!"lemma",
      w!"theorem", w!"proposition", w!"remark", w!"example", w!"proof", w!"paragraph", w!"work"]
    match core, before with
    | p :: _, some b =>
      if p == w!"in" then (match b with
        | _ :: a :: r => [w!"this", w!"the", w!"our"].contains a && (r.getLast?).any place.contains &&
            r.dropLast.all [w!"present", w!"last", w!"final", w!"second", w!"third", w!"whole"].contains
        | _ => false)
      else [w!"by", w!"with", w!"via", w!"from", w!"through"].contains p && b.length ≥ 2 && !limited b
    | p :: _, none => !limited core && core.getLast? != some w!"to" && (core.any wShowing.contains ||
        -- (not `Taking $a$ and $b$ shows that`: of these alone)
        (wWorking.contains p && !(p == w!"taking" && (match front.dropWhile (fun c => match c with | .w w => w != w!"taking" | _ => true) with
          | _ :: .m _ :: _ => true
          | _ => false))))
    | [], _ => false

/-- A subject in words that introduces a claim, before `show that`: `Comparing the two terms in the maximum
shows that`, `a direct computation shows that` (at least two words, and formulas that state
nothing, `claimingFront`). It asserts nothing; the chunks after `that` (and an optional comma). -/
def showsThat (cs : List Chunk) : Option (List Chunk) :=
  match cs with
  | .w _ :: _ => go 32 cs []
  | _ => none
where
  go : Nat → List Chunk → List Chunk → Option (List Chunk)
    | 0, _, _ => none
    | f + 1, cs, front =>
      match kw [w!"shows", w!"that"] cs <|> kw [w!"show", w!"that"] cs with
      | some r => if claimingFront front.reverse then some (optPunct 44 r) else none
      | none => match cs with
        | c :: r => if (match c with | .w _ | .m _ | .p 45 | .p 39 => true | _ => false) then go f r (c :: front) else none
        | [] => none

/-- Whether the words in front of `give $φ$` claim the formula (`The bounds for $D$ and $\Phi^2$ give …`): not after a negation, an aim or a doubt
(`wWithheld`), and not where they speak of one case or a part of the numbers alone. -/
def givingFront (front : List Chunk) : Bool :=
  let ws := spokenWords front
  !(withholds ws || refutes ws || ws.any [w!"will", w!"shall", w!"can", w!"case"].contains || ws.getLast? == some w!"to" ||
    ws.take 2 == [w!"it", w!"is"] || (ws.dropWhile (· != w!"for")).any wPartial.contains)

/-- Further citations after a first one: `CITE, CITE and CITE` (`By \eqref{a} and
Lemma~\ref{l}, …`). -/
def moreCites : Nat → List Chunk → List Codes × List Chunk
  | 0, cs => ([], cs)
  | f + 1, cs =>
    let next : Option (Codes × List Chunk) :=
      (kw [w!"and"] cs >>= cite) <|> (punct 44 cs >>= kw [w!"and"] >>= cite) <|> (punct 44 cs >>= cite)
    match next with
    | some (l, r) => let (ls, r') := moreCites f r; (l :: ls, r')
    | none => ([], cs)

/-- Discourse markers: they connect sentences and assert nothing. -/
def wMarkers : List (List Codes) :=
  [[w!"to", w!"make", w!"this", w!"precise"], [w!"consequently"], [w!"hence"], [w!"in", w!"particular"],
   [w!"however"], [w!"but"], [w!"nevertheless"], [w!"in", w!"contrast"],
   [w!"then"], [w!"thus"], [w!"therefore"], [w!"indeed"], [w!"moreover"], [w!"furthermore"],
   [w!"in", w!"addition"], [w!"finally"], [w!"again"], [w!"conversely"], [w!"similarly"], [w!"likewise"],
   [w!"in", w!"other", w!"words"], [w!"that", w!"is"], [w!"we", w!"have"], [w!"it", w!"follows", w!"that"],
   [w!"we", w!"obtain"], [w!"note", w!"that"], [w!"we", w!"see", w!"that"], [w!"more", w!"precisely"],
   [w!"this", w!"gives"], [w!"this", w!"yields"],
   [w!"equivalently"], [w!"also"], [w!"in", w!"both", w!"cases"], [w!"in", w!"either", w!"case"],
   [w!"in", w!"all", w!"cases"], [w!"in", w!"each", w!"case"], [w!"in", w!"any", w!"case"],
   [w!"by", w!"the", w!"induction", w!"hypothesis"], [w!"by", w!"the", w!"inductive", w!"hypothesis"],
   [w!"by", w!"induction", w!"hypothesis"], [w!"by", w!"the", w!"induction", w!"assumption"]]

/-- Discourse markers have no content of their own (`For the minimum` sets a topic). `words`: the claims stand after a description in words and `, so`
(`descSo`), which the reading leaves out. In a proof it is a reason in words. In a result it is a statement, and there such a reading is none. -/
inductive Topic where
  | none | maximum | minimum | words
  deriving DecidableEq, Repr, Lean.ToExpr

/-- An item label in parentheses at the start of a sentence (`(i)`, `(iv)`, `(b)`): the
part of a proof that the sentence begins. -/
def itemLabel (cs : List Chunk) : Option (List Chunk) :=
  match cs with
  | .p 40 :: .w l :: .p 41 :: r =>
    if !l.isEmpty && l.length ≤ 4 && l.all (fun c => [105, 118, 120].contains c || (l.length == 1 && 97 ≤ c && c ≤ 104))
    then some r else none
  | _ => none

/-- A topic that is not a binder: `For Gini's gamma,` (words), `For $\Phi^2$,`, `For $M_r$,` (a
symbol, which binds nothing). -/
def topicPhrase (cs : List Chunk) : Option (List Chunk) := do
  let r ← kw [w!"for"] cs
  match r with
  | .m ts :: .p 44 :: r' =>
    -- (a formula that names a symbol: no relation, no membership)
    match readFormula ts with
    | some (.id _) | some (.sub _ _) | some (.sup _ _) => some r'
    -- `For $t=1$,` before claims that speak of the value itself (`Q_1`), and not of `t`
    | some (.chain (.id v) [(.eq, .num _)]) =>
      if r'.any fun c => match c with | .m ts | .d ts _ => ts.contains (.id v) || (v.head? == some 92 && ts.contains (.cmd (v.drop 1))) | _ => false then none
      else some r'
    | _ => none
  | .w w0 :: _ =>
    if [w!"every", w!"all", w!"each", w!"any", w!"some", w!"a", w!"an", w!"the", w!"no", w!"both",
        w!"example", w!"instance"].contains w0 then none else
    let ws := r.takeWhile (fun c => match c with | .w _ => true | _ => false)
    match r.drop ws.length with
    | .p 44 :: r' => if ws.length ≤ 4 && !refutes (spokenWords ws) then some r' else none
    | _ => none
  | _ => none

/-- `With the Markov operator $\frac{r+g}2\id+\frac{r-g}2J$ of $C_{r,g}$,`: a reason in words
(with formulas that state nothing) before the claims; it asserts nothing. -/
def withReason (cs : List Chunk) : Option (List Chunk) := do
  let r ← kw [w!"with"] cs
  let ws := r.takeWhile descChunk
  let nw := (ws.filter fun c => match c with | .w _ => true | _ => false).length
  if nw < 2 || refutes (spokenWords ws) then none else
  match r.drop ws.length with
  | .p 44 :: r' => some r'
  | _ => none

def marker (cs : List Chunk) : Topic × List Chunk :=
  let cs := (itemLabel cs).getD cs
  let cs := (topicPhrase cs).getD cs
  let cs := (withReason cs).getD cs
  let cs := (showsThat cs).getD cs
  match kw [w!"for", w!"the", w!"minimum"] cs with
  | some r => (.minimum, optPunct 44 r)
  | none =>
  match kw [w!"for", w!"the", w!"maximum"] cs with
  | some r => (.maximum, optPunct 44 r)
  | none =>
    -- up to two markers in a row (`Hence, it follows that`)
    let one (cs : List Chunk) : Option (List Chunk) := wMarkers.findSome? fun m => (kw m cs).map (optPunct 44 ·)
    let tryAll (_ : List (List Codes)) : Topic × List Chunk :=
      match one cs with
      | some r => (.none, (one r).getD r)
      | none => (.none, cs)
    -- a topic in words only: `For the second region, whose boundary has two regimes,`
    match kw [w!"for", w!"the"] cs with
    | some r =>
      match wordsTo r with
      | some r' => (.none, r')
      | none => tryAll wMarkers
    | none =>
      -- a purpose: `To describe the supporting lines of the region,`
      match purpose cs with
      | some r => (.none, r)
      | none => tryAll wMarkers
where
  /-- `To WORDS,` with at least two words. -/
  purpose (cs : List Chunk) : Option (List Chunk) := do
    let r ← kw [w!"to"] cs
    let ws := r.takeWhile (fun c => match c with | .w _ => true | _ => false)
    if ws.length < 2 then none else
    match r.drop ws.length with
    | .p 44 :: r' => some r'
    | _ => none
  /-- Words up to a comma, then relative clauses `whose|which|where WORDS,`. -/
  wordsTo (cs : List Chunk) : Option (List Chunk) :=
    let ws := cs.takeWhile (fun c => match c with | .w _ => true | _ => false)
    if ws.isEmpty then none else
    match cs.drop ws.length with
    | .p 44 :: r =>
      match r with
      | .w v :: r' =>
        if v == w!"whose" || v == w!"which" || v == w!"where" then
          let ws' := r'.takeWhile (fun c => match c with | .w _ => true | _ => false)
          match r'.drop ws'.length with
          | .p 44 :: r'' => if ws'.isEmpty then none else some r''
          | _ => none
        else some r
      | _ => some r
    | _ => none

inductive Bind where
  | every (vars : List Codes) (dom : MT)
  | noun (np : List Chunk)
  | on (dom : MT)
  /-- `If $φ$, then …`: the free variables of `φ` range over the real numbers
  subject to `φ`. -/
  | ifCond (cond : MT)
  /-- `For $x\in A$ and $y\in B$,`. -/
  | many (bs : List Bind)
  /-- A binder written as a hypothesis (`If $n$ is an even integer,`, `If $a$ and $b$ are
  positive,`): about variables that are already bound, the hypothesis that they are as it
  says; otherwise the binder. -/
  | hyp (b : Bind)
  deriving Repr, Inhabited, Lean.ToExpr

/-- How the first words of a sentence introduce its letters: by a condition (`cond`: `If $x>0$, …`), by a range (`range`: `For $x>0$, …`), by
a range that names every value (`every`: `For every $x>0$, …`, `Every integer $n$ …`), for the sentences after it (`keep`: `Let $x>0$.`), or
by none of these words. -/
inductive Lead where
  | cond | range | every | keep | other
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- What the words of a sentence say of the assumptions before it. -/
structure Turn where
  /-- `Conversely, …` -/
  converse : Bool := false
  /-- `Suppose first that …`: the first of several cases. -/
  first : Bool := false
  /-- `Without loss of generality, assume that …`, `We may assume that …`: not the assumption that a contradiction refutes, nor one that another
  case replaces. -/
  costless : Bool := false
  /-- `Now let $x\le1$.`, `Then let …`: the sentence goes on to something else. -/
  next : Bool := false
  /-- `On the other hand, let $x\le1$.`: the opposite of the case before it. -/
  opposite : Bool := false
  /-- The sentence has a word such as `suppose`. A condition that it states without one belongs to the object that it introduces (`Let $c>0$ be such
  that …`): no assumption either. -/
  assumes : Bool := false
  /-- The sentence joins two statements by `and` without a comma in front of a range: `Suppose that $f\ge0$ and $g\ge0$ for $x>0$.` -/
  joined : Bool := false
  /-- `Hence …`, `Therefore …`, `It follows that …`, `This shows that …`: the sentence draws a conclusion from those before it. -/
  concludes : Bool := false
  deriving Repr, Inhabited, Lean.ToExpr

/-- The letters that a binder names, as far as its formulas show them: those that it binds, and those of its bounds, domains and conditions. -/
def namedBy (b : Bind) : List Codes :=
  let one (b : Bind) : List Codes := match b with
    | .every vs d => vs ++ MT.names 64 d
    | .ifCond φ => MT.names 64 φ
    | _ => []
  match b with
  | .many bs => bs.flatMap one
  | b => one b

/-- A formula that says where letters of `known` lie, `$x>0$`, `$0<x<y$`, `$x\ne a$`, `$x\in B$`: a condition on them, not a new variable with
the same name. -/
def rangeOn (known : List Codes) (ts : List MTok) : Option MT := do
  if Math.hasAlso ts then none
  let (φ, _) ← formula [.m ts]
  let own : Bool := match binderMath ts, φ with
    | some (vs, _), _ => !vs.isEmpty && vs.all known.contains
    | none, .chain (.id v) rs => !rs.isEmpty && known.contains v && rs.all fun (rel, _) => [Rel.lt, .le, .gt, .ge, .ne, .mem, .nmem].contains rel
    | _, _ => false
  if own then some φ else none

/-- Further `and $y\in B$` after a binder. A range of letters that the binders before it name already (`For $x<y$ and $x>0$, …`, `For $x\in A$
and $x\ne0$, …`) is a condition on them. `known`: the letters of the binder before the list. -/
def moreAnd (known : List Codes) : Nat → List Chunk → List Bind → List Bind × List Chunk
  | 0, cs, acc => (acc.reverse, cs)
  | f + 1, cs, acc =>
    match (do
        let r ← kw [w!"and"] cs
        let (ts, r') ← mathChunk r
        match rangeOn (known ++ acc.flatMap namedBy) ts with
        | some φ => some (Bind.ifCond φ, r')
        | none =>
          let (vs, dom) ← binderMath ts
          some (Bind.every vs dom, r')) with
    | some (b, r) => moreAnd known f r (b :: acc)
    | none => (acc.reverse, cs)

/-- `with $φ$ [and $ψ$]` or `such that $φ$` after a binder: conditions on its variables. -/
def withConds (cs : List Chunk) : Option (MT × List Chunk) := do
  let r ← kw [w!"with"] cs <|> kw [w!"such", w!"that"] cs
  let (m, r1) ← formula r
  -- (`with $f(x)\le g(x)$ for all $x\in[a,b]$`: for all of them)
  let (m, r1) := match (do
      let r2 ← kw [w!"for", w!"all"] r1 <|> kw [w!"for", w!"every"] r1
      let (ts, r3) ← mathChunk r2
      let (vs, dom) ← binderMath ts
      some (MT.quant true vs dom m, r3)) <|> (do
      -- (`for all real numbers $x$ and $y$`, `for every integer $n$`: the numbers of the noun)
      let r2 ← kw [w!"for", w!"all"] r1 <|> kw [w!"for", w!"every"] r1 <|> kw [w!"for", w!"each"] r1
      let (dom, r3) ← (kw [w!"real", w!"numbers"] r2 <|> kw [w!"real", w!"number"] r2 <|> kw [w!"reals"] r2).map
          (MT.id w!"\\mathbb{R}", ·) <|>
        (kw [w!"integers"] r2 <|> kw [w!"integer"] r2).map (MT.id w!"\\mathbb{Z}", ·)
      let name (ts : List MTok) : Option Codes := match ts with | [.id v] => some v | _ => none
      let (vs, r4) ← match r3 with
        | .m a :: .w n :: .m b :: r4 => if n == w!"and" then (do some ([← name a, ← name b], r4)) else none
        | .m a :: .p 44 :: .m b :: r4 => do some ([← name a, ← name b], r4)
        | .m [.id a] :: r4 => some ([a], r4)
        | .m [.id a, .sym 44, .id b] :: r4 => some ([a, b], r4)
        | _ => none
      some (MT.quant true vs dom m, r4)) with
    | some res => res
    | none => (m, r1)
  -- `with $φ$, $ψ$, or $χ$`, `with $φ$ or $ψ$`: one of the conditions
  let rec orList : Nat → List MT → List Chunk → Option (List MT × List Chunk)
    | 0, _, _ => none
    | f + 1, acc, r =>
      match kw [w!"or"] r <|> (punct 44 r >>= kw [w!"or"]) with
      | some r' => do let (m', r'') ← formula r'; some ((m' :: acc).reverse, r'')
      | none => do
        let r' ← punct 44 r
        let (m', r'') ← formula r'
        orList f (m' :: acc) r''
  match orList 6 [m] r1 with
  | some (ms, r3) => some (ms.tail.foldl (fun a b => MT.lor a b) (ms.headD m), r3)
  | none =>
  match (do let r2 ← kw [w!"and"] r1; formula r2) with
  | some (m2, r3) => some (.conj [m, m2], r3)
  | none => some (m, r1)

/-- A binder followed by optional conditions. -/
def withBind (b : Bind) (cs : List Chunk) : Bind × List Chunk :=
  match withConds cs with
  | some (c, r) => (.many [b, .ifCond c], r)
  | none => (b, cs)

/-- `$x\in A$ with $φ$ and $y\in B$ [with $ψ$]`: binders written as formulas, each with the
condition after it. After a condition, `and $y\in B$` binds where it is a membership of
letters that the binders before it do not bind (`with $φ$ and $x\ne a$` is a second
condition). -/
def condBinders : Nat → List Codes → List Chunk → List Bind → Option (List Bind × List Chunk)
  | 0, _, _, _ => none
  | f + 1, bound, cs, acc => do
    let (ts, r1) ← mathChunk cs
    let (vs, d) ← binderMath ts
    let bound := bound ++ vs
    let newBinder (r : List Chunk) : Option (List Chunk) := do
      let r3 ← kw [w!"and"] r
      let (ts', _) ← mathChunk r3
      let (vs', _) ← binderMath ts'
      if !(ts'.contains (.cmd w!"in")) || vs'.any bound.contains then none
      some r3
    let (bs, r2) : List Bind × List Chunk := match (do
        let r ← kw [w!"with"] r1 <|> kw [w!"such", w!"that"] r1
        let (φ, r') ← formula r
        some (φ, r')) with
      | some (φ, r') =>
        if (newBinder r').isSome then ([.every vs d, .ifCond φ], r') else
        (match withConds r1 with
        | some (c, r'') => ([.every vs d, .ifCond c], r'')
        | none => ([.every vs d, .ifCond φ], r'))
      | none => ([.every vs d], r1)
    match newBinder r2 with
    | some r3 => condBinders f bound r3 (acc ++ bs)
    | none => some (acc ++ bs, r2)

/-- A chain of smallness conditions `0<a\ll b\ll 1` (also `C^{-1}\ll …`): the variables
from right to left, each after a threshold `@c…` that is existential (there is a
threshold such that the claim holds for every value below it). `a\ll b` is `a<c\,b`;
`C^{-1}\ll b` is `C>1/(c\,b)`. The rightmost term bounds the last variable and may use
the variables bound before. -/
def smallBinder (ts : List MTok) : Option Bind := do
  if Math.hasAlso ts then none
  let inf : MT := .id w!"\\infty"
  let m ← readFormula ts
  let (elems, rels) ← match m with
    | .chain x rs => some (x :: rs.map (·.2), rs.map (·.1))
    | _ => none
  if !rels.contains .ll then none else
  -- an optional `0<` in front
  let (elems, rels) := match elems, rels with
    | .num 0 :: es, .lt :: rs => (es, rs)
    | _, _ => (elems, rels)
  if !rels.all (· == .ll) || elems.length < 2 then none else
  let named : MT → Option (Codes × Bool) := fun e => match e with
    | .id x => some (x, false)
    | .sub (.id k) (.id i) => some (k ++ [95] ++ i, false)
    | .sup (.id x) (.neg (.num 1)) => some (x, true)
    | _ => none
  -- (variable, inverse?, the term it is small against), from right to left
  let rec pairs : List MT → List (Codes × Bool × MT) → Option (List (Codes × Bool × MT))
    | [_], acc => some acc
    | a :: b :: rest, acc => do
      let (x, inv) ← named a
      pairs (b :: rest) ((x, inv, b) :: acc)
    | [], acc => some acc
  let ps ← pairs elems []
  some (.many (ps.flatMap fun (x, inv, b) =>
    let c := w!"@c" ++ x
    -- the bound refers to the variable's own value when the term is an inverse
    let bound : MT := match b with
      | .sup (.id y) (.neg (.num 1)) => .frac (.num 1) (.id y)
      | _ => b
    [Bind.every [c] (.ival (.num 0) inf true true),
     Bind.every [x] (if inv then .ival (.frac (.num 1) (.mul (.id c) bound)) inf true true
       else .ival (.num 0) (.mul (.id c) bound) true true)]))

/-- A name for the tokens of a variable (`n`, `\varepsilon`, `s_0`). -/
def toksName (ts : List MTok) : Codes :=
  ts.flatMap fun t => match t with
    | .id c => c
    | .cmd c => 92 :: c
    | .digit d => [48 + d]
    | .sym s => [s]
    | .lb => [123]
    | .rb => [125]
    | _ => []

/-- `sufficiently large|small [fixed] [NP] $v$`, `large|small enough …`: there is a threshold
(`@N…` for a large `v`, `@d…>0` for a small one) such that the rest holds for every `v`
beyond it: `v\ge N`, or `0<v<d` (also `0\le v<d`). A small variable must be bounded below
by `0` (`$\varepsilon>0$`, or the word `positive`). -/
def sufficientBinder (cs : List Chunk) : Option (Bind × List Chunk) := do
  let (large, r) ← ((kw [w!"sufficiently", w!"large"] cs <|> kw [w!"large", w!"enough"] cs).map (true, ·)) <|>
    ((kw [w!"sufficiently", w!"small"] cs <|> kw [w!"small", w!"enough"] cs).map (false, ·))
  let r := (kw [w!"fixed"] r).getD r
  let ws := r.takeWhile fun c => match c with | .w _ | .p 45 => true | _ => false
  let (ts, r') ← mathChunk (r.drop ws.length)
  let isName (xs : List MTok) : Bool := !xs.isEmpty && xs.all fun t => match t with
    | .id _ | .digit _ | .sym 95 | .lb | .rb => true
    | .cmd c => isLetterName c
    | _ => false
  let positive := ws.any fun c => match c with | .w w => w == w!"positive" | _ => false
  -- the variable, and whether `0\le v` (rather than `0<v`) bounds it
  let (v, closed) ← match ts.reverse with
    | .digit 0 :: .sym 62 :: rv => if isName rv.reverse then some (rv.reverse, false) else none
    | .digit 0 :: .cmd g :: rv =>
      if (g == w!"ge" || g == w!"geq") && isName rv.reverse then some (rv.reverse, true) else none
    | _ => match ts with
      | .digit 0 :: .sym 60 :: v => if isName v then some (v, false) else none
      | .digit 0 :: .cmd l :: v => if (l == w!"le" || l == w!"leq") && isName v then some (v, true) else none
      | _ => if isName ts then some (ts, false) else none
  let bounded := v.length != ts.length || positive
  let name := toksName v
  let inf : MT := .id w!"\\infty"
  if large then
    if v.length != ts.length then none else
    let t := w!"@N" ++ name
    -- (an index name without a noun is an integer, as in `\lim_{n\to\infty}`)
    let index := match v with | [.id n] => isIndexNamed n | _ => false
    let vb : Bind := if ws.isEmpty then
        (if index then .every [name] (.setOf (.id name) (.id w!"\\mathbb{Z}") [.chain (.id name) [(.ge, .id t)]])
        else .every [name] (.ival (.id t) inf false true))
      else .noun (ws ++ [.m (v ++ [.cmd w!"ge", .id t])])
    some (.many [.every [t] (.id w!"\\mathbb{R}"), vb], r')
  else
    if !bounded then none else
    let t := w!"@d" ++ name
    let vb : Bind := if ws.isEmpty then .every [name] (.ival (.num 0) (.id t) (!closed) true)
      else .noun (ws ++ [.m ([.digit 0, if closed then .cmd w!"le" else .sym 60] ++ v ++ [.sym 60, .id t])])
    some (.many [.every [t] (.ival (.num 0) inf true true), vb], r')

/-- The tokens of a name (`Q`, `\nu`, `N_0`, `c_k`). -/
def nameToks : MT → Option (List MTok)
  | .id v => some (match v with | 92 :: c => [.cmd c] | _ => [.id v])
  | .sub (.id k) (.num n) =>
    some ([.id k, .sym 95] ++ (if n < 10 then [.digit n] else [.lb] ++ (Nat.toDigits 10 n).map (fun c => MTok.digit (c.toNat - 48)) ++ [.rb]))
  | .sub (.id k) (.id i) => some ([.id k, .sym 95] ++ (match i with | 92 :: c => [.cmd c] | _ => [.id i]))
  | _ => none

/-- The key of a name (`Q`, `N_0`, `c_k`). -/
def nameKey : MT → Option Codes
  | .id v => some v
  | .sub (.id k) (.num n) => some (k ++ [95] ++ (Nat.toDigits 10 n).map Char.toNat)
  | .sub (.id k) (.id i) => some (k ++ [95] ++ i)
  | _ => none

/-- A constant whose name states what it depends on: `Q(\nu)`, `Q=Q(\nu)`, `c(C)>0`,
`w_0=w_0(d,\kappa)>0`. The constant (`Q`, with its bound) and the pair of the name and the
symbol. -/
def depBinder (ts : List MTok) : Option (List MTok × MT × MT × List (Rel × MT)) := do
  let m ← readFormula ts
  let isName (x : MT) : Bool := match x with
    | .id _ | .sub (.id _) (.num _) | .sub (.id _) (.id _) => true
    | _ => false
  let dep (x : MT) : Option (MT × MT) := match x with
    | .app nm args => if isName nm && !args.isEmpty && args.all isName then some (x, nm) else none
    | _ => none
  let ((al, nm), rest) ← match m with
    | .app .. => do let a ← dep m; some (a, [])
    | .chain x rs =>
      match dep x, rs with
      | some a, _ => some (a, rs)
      | none, (.eq, y) :: rs' => do
        let a ← dep y
        if (nameKey a.2).isSome && nameKey a.2 == nameKey x then some (a, rs') else none
      | none, _ => none
    | _ => none
  let toks ← nameToks nm
  some (toks, al, nm, rest)

/-- Words of a noun phrase that take the formula after them as their object. -/
def takesObject (w : Codes) : Bool :=
  [w!"of", w!"in", w!"on", w!"at", w!"from", w!"to", w!"than", w!"by", w!"with", w!"without", w!"over", w!"under", w!"between", w!"and", w!"or", w!"for",
   w!"into", w!"onto", w!"through", w!"via", w!"modulo", w!"as", w!"except", w!"about", w!"above", w!"below", w!"beyond", w!"near", w!"equal",
   w!"dividing", w!"divisible", w!"containing", w!"contained", w!"satisfying", w!"extending", w!"avoiding", w!"joining", w!"connecting",
   w!"exceeding", w!"generating", w!"fixing", w!"meeting", w!"intersecting", w!"not", w!"such", w!"that", w!"where", w!"whose"].contains w

/-- Whether the formula after the words `before` (the last of them first) is the name of the object of the noun phrase (`an integer
$Q(\nu)$`) and not the object of one of its words (`a path from $f(u)$ to $f(w)$`, `a divisor of $f(n)$`). -/
def namesObject (before : List Chunk) : Bool :=
  -- (a formula before it belongs to a word with a hyphen, `a $3$-regular graph $G(n)$`)
  let rec go : List Chunk → Bool
    | .p 45 :: .m _ :: r => go r
    | .m _ :: _ => false
    | _ :: r => go r
    | [] => true
  (match before with | .w w :: _ => !takesObject w | _ => false) && go before

/-- The variable before `sufficiently large|small`: `$n$ [is] sufficiently large`, `$n$ [is] large
enough`, `$n$ is a sufficiently large integer`, `$\varepsilon>0$ is sufficiently small`; as
`sufficientBinder`. -/
def postSufficient (cs : List Chunk) : Option (Bind × List Chunk) := do
  let (ts, r) ← mathChunk cs
  let r := (kw [w!"is"] r <|> kw [w!"are"] r).getD r
  let size (r : List Chunk) : Option (Codes × List Chunk) :=
    ((kw [w!"sufficiently", w!"large"] r <|> kw [w!"large", w!"enough"] r).map (w!"large", ·)) <|>
    ((kw [w!"sufficiently", w!"small"] r <|> kw [w!"small", w!"enough"] r).map (w!"small", ·))
  (do
    -- `is a sufficiently large integer`
    let r1 ← kw [w!"a"] r <|> kw [w!"an"] r
    let (s, r2) ← size r1
    let ws := r2.takeWhile fun c => match c with
      | .w w => ![w!"then", w!"and", w!"such", w!"with", w!"we"].contains w
      | .p 45 => true
      | _ => false
    if ws.isEmpty then none else
    let (b, _) ← sufficientBinder ([.w w!"sufficiently", .w s] ++ ws ++ [.m ts])
    some (b, r2.drop ws.length)) <|> do
  let (s, r1) ← size r
  let (b, _) ← sufficientBinder [.w w!"sufficiently", .w s, .m ts]
  some (b, r1)

/-- `, $ψ$, or $χ$` or ` or $χ$` after a condition `with $φ$`: the further conditions, of
which one holds (the chunks, and the rest). -/
def orTail : Nat → List Chunk → List Chunk → Option (List Chunk × List Chunk)
  | 0, _, _ => none
  | f + 1, cs, acc =>
    match cs with
    | .w o :: .m m :: rest => if o == w!"or" then some ((acc.reverse ++ [.w o, .m m]), rest) else none
    | .p 44 :: .w o :: .m m :: rest => if o == w!"or" then some ((acc.reverse ++ [.p 44, .w o, .m m]), rest) else none
    | .p 44 :: .m m :: rest => orTail f rest (.m m :: .p 44 :: acc)
    | _ => none

/-- The verbs that begin the sentence after its binders, with or without a comma before them:
`For $x\in A$ let …`, `For every integer $n$ we set …`. -/
def verbAfterBinder (w : Codes) : Bool :=
  [w!"there", w!"set", w!"define", w!"write", w!"put", w!"let", w!"we", w!"consider"].contains (lower w)

/-- A noun phrase of a binder, up to a comma, `and every|each|all`, `and $…$`, or `there`. -/
def npUpTo : Nat → List Chunk → List Chunk → List Chunk × List Chunk
  | 0, cs, acc => (acc.reverse, cs)
  | _ + 1, [], acc => (acc.reverse, [])
  | f + 1, c :: rest, acc =>
    let stop := match c with
      | .p 44 => true
      -- (`For every positive integer $n$ let …`: the verb of the sentence after the letter,
      -- where the comma is left out)
      | .w w => w == w!"there" || (verbAfterBinder w && (match acc.head? with | some (.m _) => true | _ => false))
      | _ => false
    let andNext := match c, rest with
      | .w a, .w e :: _ => a == w!"and" && (e == w!"every" || e == w!"each" || e == w!"all")
      | .w a, .m _ :: _ => a == w!"and"
      | _, _ => false
    if stop || andNext then (acc.reverse, c :: rest) else npUpTo f rest (c :: acc)

/-- `(a_n)`: the name of a sequence, by its terms. -/
def seqParenName (n : List MTok) : Bool :=
  n.head? == some (.sym 40) && n.getLast? == some (.sym 41) && n.length ≥ 5 &&
    (n.drop 1).dropLast.contains (.sym 95) && (n.drop 1).dropLast.all fun t => match t with
      | .id _ | .digit _ | .sym 95 | .lb | .rb => true
      | .cmd c => isLetterName c
      | _ => false

/-- The variables of `a,b`, `a,b\ge1` or `c_1,c_2>0`, each with the bound written after the
last (`a\ge1`, `b\ge1`). -/
def splitVars (ts : List MTok) : Option (List (List MTok)) := do
  let parts := (Math.commaParts (ts.length + 1) 0 [] ts []).filter (!·.isEmpty)
  if parts.length < 2 then none else
  let last ← parts.getLast?
  let i := (last.findIdx? fun t => (Math.relOf t).isSome).getD last.length
  let (lastName, suffix) := (last.take i, last.drop i)
  let names := parts.dropLast ++ [lastName]
  -- (each is the name of one variable: no relation, no operation)
  if names.any (fun n => n.isEmpty || (!seqParenName n && n.any fun t => match t with
      | .id _ | .digit _ | .sym 95 | .lb | .rb => false
      | .cmd c => !isLetterName c
      | _ => true)) then none
  else some (names.map (· ++ suffix))

/-- The variables of `$x$ and $y$`, `$x$, $y$ and $z$` (each formula the name of one
variable), joined as `x,y,z`; any other formula is returned as it is. -/
def joinedVars (cs : List Chunk) : Option (List MTok × List Chunk) := do
  let (ts, r) ← mathChunk cs
  let isName (n : List MTok) : Bool := seqParenName n || (!n.isEmpty && n.all fun t => match t with
    | .id _ | .digit _ | .sym 95 | .lb | .rb => true
    | .cmd c => isLetterName c
    | _ => false)
  let rec go : Nat → List MTok → List Chunk → List MTok × List Chunk
    | 0, acc, r => (acc, r)
    | f + 1, acc, r =>
      match (punct 44 r >>= kw [w!"and"]) <|> kw [w!"and"] r <|> punct 44 r with
      | some (.m b :: r2) => if isName b then go f (acc ++ [.sym 44] ++ b) r2 else (acc, r)
      | _ => (acc, r)
  if isName ts then some (go (r.length + 1) ts r) else
  -- (`$a_1,\ldots,a_n$ and $b_1,\ldots,b_n$`: two sequences, apart by `;`)
  if (seqVars ts).isSome then
    match (punct 44 r >>= kw [w!"and"]) <|> kw [w!"and"] r with
    | some (.m b :: r2) => if (seqVars b).isSome then some (ts ++ [.sym 59] ++ b, r2) else some (ts, r)
    | _ => some (ts, r)
  else some (ts, r)

/-- The letters of a chain, `x<y` or `n\ge k\ge0`, and of a congruence `a\equiv b\pmod5`: letters and numbers. -/
def chainLetters (ts : List MTok) : Option (List Codes) := do
  let m ← readFormula ts
  let .chain (.id x) rest := m | none
  let ys ← rest.mapM fun (_, y) => match y with
    | .id y => some (some y)
    | .num _ => some none
    | .app (.id f) [.id y, _] => if f == w!"@mod" then some (some y) else none
    | _ => none
  let ys := ys.filterMap id
  if ys.isEmpty then none else some (x :: ys)

/-- The name of one variable: a letter, or a letter with a number below it (`a_1`; `a_n` may be a term). -/
def plainName (ts : List MTok) : Bool := match ts with
  | [.id _] => true
  | [.cmd c] => isLetterName c
  | _ => !(ts.any fun t => (Math.relOf t).isSome) && match readFormula ts with | some (.sub (.id _) (.num _)) => true | _ => false

/-- What stands between the relations of a formula. -/
def betweenRels (ts : List MTok) : List (List MTok) :=
  ts.foldr (fun t acc => if (Math.relOf t).isSome then [] :: acc else match acc with
    | p :: r => (t :: p) :: r
    | [] => [[t]]) [[]]

/-- A noun in the plural (`class`, `basis`, `modulus` are none). -/
def pluralNounWord (w : Codes) : Bool := match w.reverse with
  | 115 :: c :: _ => c != 115 && c != 117 && c != 105
  | _ => false

/-- The names of a list behind a noun in the plural, whichever of them have a bound: `$a>0$ and $b$`, `$a\ne0$, $b$ and $c$`, `$a$ and $b,c\ge1$`,
`$a<b$ and $c$`. The noun counts for all of them. Each name with its bound (a chain of names as it is), and the rest; `none` where a formula may be a
claim (`for all integers $n\ge1$, $a>n$ and $b>n$.`) or says itself what its letter is (`integers $n\ge1$ and $x\in\mathbb{R}$`, `… and $\varepsilon>0$`).
`numbers`: the noun is one of numbers, `integers $a\in A$ and $b\in B$`. The conditions are those that begin with a letter of the list and introduce another
one, `$a<b$ and $b<c$`. -/
def boundedNames (numbers : Bool) (first : List MTok) (r : List Chunk) : Option (List (List MTok) × List MT × List Chunk) := do
  let rels (ts : List MTok) : List Rel := ts.filterMap Math.relOf
  let namesIn (ts : List MTok) : List Codes := ((betweenRels ts).filter plainName).map toksName
  -- (a formula of the list: names with one bound behind them, or one with bounds or a chain)
  let part (ts : List MTok) : Option (List (List MTok)) :=
    let vs := (splitVars ts).getD [ts]
    if vs.all fun v => match rels v with
      | [] => plainName v
      | rs => !(namesIn v).isEmpty && rs.all [Rel.lt, .le, .gt, .ge, .ne, .dvd, .ndvd, .mem, .nmem, .subset, .psubset].contains
    then some vs else none
  let greek (ts : List MTok) : Bool := match ts with | .cmd c :: _ => Math.greekNames.contains c | _ => false
  let next (ts : List MTok) : Option (List (List MTok)) := do
    -- (a set with a letter of its own; `x\in\mathbb{R}` says what `x` is)
    let ofSet : Bool := match ts.reverse with
      | .id s :: .cmd i :: _ => i == w!"in" && s.head? != some 92 && numbers && (rels first).contains .mem
      | _ => false
    if greek ts && !greek first && !(rels ts).isEmpty then none
    if !ofSet && (rels ts).any [Rel.mem, .nmem, .subset, .psubset].contains then none
    part ts
  -- (what stands behind the list: no verb of `$b$ is even`)
  let ends (r : List Chunk) : Bool := match r with
    | [] => true
    | .p c :: _ => c != 45
    | .w w :: _ => w.getLast? != some 115 && ![w!"can", w!"cannot", w!"may", w!"must", w!"will", w!"would", w!"could", w!"might", w!"should"].contains w
    | _ => false
  let claimed (r : List Chunk) : Bool := match r with
    | .w w :: _ | .p 44 :: .w w :: _ => ![w!"with", w!"such", w!"we", w!"the", w!"there", w!"let"].contains w
    | _ => true
  let rec go : Nat → Bool → List Chunk → List (List MTok) → Option (List (List MTok) × List Chunk)
    | 0, _, _, _ => none
    | f + 1, comma, cs, acc =>
      let done (acc : List (List MTok)) (r : List Chunk) : Option (List (List MTok) × List Chunk) :=
        if !ends r || (comma && acc.all (fun v => !(rels v).isEmpty) && claimed r) then none else some (acc, r)
      match cs with
      | .p 44 :: .w w :: .m b :: r => if w == w!"and" then do done (acc ++ (← next b)) r else none
      | .w w :: .m b :: r => if w == w!"and" then do
          let acc := acc ++ (← next b)
          go f comma r acc <|> done acc r else none
      | .p 44 :: .m b :: r => do
        let acc := acc ++ (← next b)
        go f true r acc <|> (match r with
          | .w w :: _ => if w == w!"with" || w == w!"such" then some (acc, r) else none
          | _ => none)
      | _ => none
  let vs0 ← part first
  let (vs, r') ← go (r.length + 1) false r []
  -- (no name twice: `$a>0$ and $a<5$` is a condition on one letter. `$n>k$ and $k$` names `k` alone the second time, and `$a<b$ and $b<c$` introduces `c`)
  let add (acc : Option (List (List MTok) × List MT)) (v : List MTok) : Option (List (List MTok) × List MT) := do
    let (acc, conds) ← acc
    let n ← (namesIn v).head?
    let there := acc.flatMap namesIn
    if !there.contains n then some (acc ++ [v], conds) else
    if (rels v).isEmpty then (if acc.contains v then none else some (acc, conds)) else
    let new := ((betweenRels v).filter plainName).filter fun x => !there.contains (toksName x)
    if new.isEmpty then none else some (acc ++ new, conds ++ [← readFormula v])
  let (vs, conds) ← (vs0 ++ vs).foldl add (some ([], []))
  some (vs, conds, r')

/-- One binder after `for every|each|all`: a smallness chain, `$x\in A$` (with
conditions), or `NP $x$` (`For every LTD copula $C$`, as `For an LTD copula $C$`). -/
def everyOne (r : List Chunk) : Option (Bind × List Chunk) :=
  sufficientBinder r <|>
  (do
    let (ts, r') ← mathChunk r
    let b ← smallBinder ts
    some (b, r')) <|>
  (do
    let (ts, r') ← mathChunk r
    let (vs, dom) ← binderMath ts
    some (withBind (.every vs dom) r')) <|>
  (do
    -- `all integers $a,b\ge1$`, `all positive integers $a$ and $b$`: a binder for each
    let (np, r') := npUpTo (r.length + 1) r []
    -- (a formula before the noun: `all $n\times n$ matrices $A$ and $B$`, `all $k$-regular graphs`)
    let lead : List Chunk := match np with
      | .m t :: .p 45 :: .w _ :: _ => [.m t, .p 45]
      | .m t :: .w _ :: _ => if t.contains (.cmd w!"times") then [.m t] else []
      | _ => []
    let ws0 := (np.drop lead.length).takeWhile fun c => match c with | .w _ => true | _ => false
    -- `all distinct primes $p,q$`: a condition on all of them
    let (ws, ps) := collectiveWords 8 ws0
    if ws.isEmpty then none else
    let ws := lead ++ ws
    let ws0 := lead ++ ws0
    let noun : Codes := match ws.getLast? with | some (.w w) => w | _ => []
    let numbers : Bool := [w!"integers", w!"numbers", w!"primes", w!"reals", w!"rationals", w!"naturals"].contains noun
    -- `all integers $a>0$ and $b$`: a list of names, some with bounds
    let listed : Option (List (List MTok) × List Bind × List Chunk) := do
      let [.m ts] := np.drop ws0.length | none
      if !pluralNounWord noun then none
      let (vs, cs, r'') ← boundedNames numbers ts r'
      -- (`distinct integers $a<b$ and $c$`: the names of a chain are not taken apart for the words)
      if !ps.isEmpty && vs.any (fun v => ((betweenRels v).filter plainName).length > 1) then none
      some (vs, cs.map Bind.ifCond, r'')
    -- (`all integers $a<b$ and $b<c$`)
    let linked : List Bind := (listed.map (·.2.1)).getD []
    let (vars, conds, r'') : List (List MTok) × List Bind × List Chunk ← if let some (vs, _, r'') := listed then some (vs, [], r'') else
      match np.drop ws0.length, r' with
      | [.m [a]], .w w :: .m [b] :: r'' => if w == w!"and" then some ([[a], [b]], [], r'') else none
      -- `all real numbers $a_1,\ldots,a_n$ and $b_1,\ldots,b_n$`: two sequences
      | [.m sa], .w w :: .m sb :: r'' =>
        if w == w!"and" && (seqVars sa).isSome && (seqVars sb).isSome then some ([sa, sb], [], r'') else none
      -- `all real numbers $a$, $b$ and $c$`: names separated by commas, the last after `and`
      | [.m [a]], .p 44 :: rest =>
        let rec names : Nat → List Chunk → List (List MTok) → Option (List (List MTok) × List Chunk)
          | 0, _, _ => none
          | f + 1, cs, acc =>
            match cs with
            | .m [b] :: .p 44 :: .w w :: .m [c] :: r => if w == w!"and" then some ((acc ++ [[b], [c]]), r) else none
            | .m [b] :: .w w :: .m [c] :: r => if w == w!"and" then some ((acc ++ [[b], [c]]), r) else none
            | .m [b] :: .p 44 :: r => names f r (acc ++ [[b]])
            -- (`all real numbers $a$, $b$ with $a<b$`: the last name before a condition)
            | .m [b] :: r@(.w w :: _) => if w == w!"with" || w == w!"such" then some (acc ++ [[b]], r) else none
            | _ => none
        let isName (t : MTok) : Bool := match t with | .id _ => true | .cmd c => isLetterName c | _ => false
        let plural := match ws.getLast? with
          | some (.w w) => w.getLast? == some 115
          | _ => false
        if !plural || !isName a then none else
        let (vs, r'') ← names (rest.length + 1) rest [[a]]
        if !(vs.all fun v => match v with | [t] => isName t | _ => false) then none else
        some (vs, [], r'')
      | [.m ts], _ => ((seqBound ts).map fun _ => ([ts], [], r')) <|> (splitVars ts).map (·, [], r') <|>
        -- `all integers $n\ge k\ge0$`: the variables of the chain that are not in force (`Compile.pluralNouns`; after a
        -- plural noun: `every integer $b\ge c$` bounds `b` by `c`)
        (do
          let plural := match ws.getLast? with
            | some (.w w) => w.getLast? == some 115
            | _ => false
          if !plural then none
          discard <| chainLetters ts
          some ([ts], [], r'))
      -- `all real numbers $x,y$ with $y\ne0$`: a condition on all of them
      | .m ts :: post, _ => do
        let (c, rest) ← withConds post
        if !rest.isEmpty then none else
        let vars ← ((seqBound ts).map fun _ => [ts]) <|> splitVars ts
        some (vars, [Bind.ifCond c], r')
      | _, _ => none
    let chain : List (List MTok) := match vars with
      | [ts] => ((chainLetters ts).getD []).map fun n => [MTok.id n]
      | _ => []
    let one : Bool := vars.length < 2 && chain.isEmpty
    -- (a condition on all of them after the names, `with $a<b$`)
    let (conds, r'') : List Bind × List Chunk := if !conds.isEmpty || one then (conds, r'') else
      match withConds r'' with
      | some (c, r3) => ([Bind.ifCond c], r3)
      | none => (conds, r'')
    -- (`all vectors $x$ and $y$ in $\mathbb{R}^n$`: a complement after the names, of each)
    let (post, r'') : List Chunk × List Chunk := if one || !conds.isEmpty then ([], r'') else
      match r'' with
      | .w p :: .m t :: rest =>
        if [w!"in", w!"of", w!"on", w!"over"].contains p then
          match withConds rest with
          | some _ => ([.w p, .m t], rest)
          | none => ([.w p, .m t], rest)
        else ([], r'')
      | _ => ([], r'')
    let (conds, r'') : List Bind × List Chunk := if post.isEmpty || !conds.isEmpty then (conds, r'') else
      match withConds r'' with
      | some (c, r3) => ([Bind.ifCond c], r3)
      | none => (conds, r'')
    let together : List Bind ← if ps.isEmpty then some [] else (collectiveCond ps (if chain.isEmpty then vars else chain) (ws ++ post)).map ([.ifCond ·])
    some (Bind.many (vars.map (fun v => Bind.noun (ws ++ post ++ [.m v])) ++ linked ++ together ++ conds), r'')) <|>
  (do
    -- `every sequence $x$ in $[0,1]$`, `every probability measure $\gamma$ on $[0,1]^2$`: a
    -- noun of the vocabulary with its variable inside the phrase
    let (np, r') := npUpTo (r.length + 1) r []
    let ws := np.takeWhile fun c => match c with | .w _ => true | _ => false
    match ws.isEmpty, np.drop ws.length with
    | false, [.m [.id _], .w p, .m _] | false, [.m [.cmd _], .w p, .m _] =>
      if p == w!"in" || p == w!"on" then some (.noun np, r') else none
    | _, _ => none) <|>
  (do
    let (np, r') := npUpTo (r.length + 1) r []
    match np.head?, np.getLast? with
    | some (.w _), some (.m [.id _]) | some (.w _), some (.m [.cmd _]) => some (.noun np, r')
    -- `every integer $n\ge1$`, `every integer $n$ with $n\ge1$`: one variable with a bound
    | some (.w _), some (.m ts) =>
      -- (`every continuous map $f\colon X\to Y$`: a map with its signature)
      if (readSig ts).isSome then some (.noun np, r') else
      match binderMath ts, hatName ts with
      | some ([_], _), _ | _, some (_, []) => some (.noun np, r')
      -- `every integer $n_0$`
      | _, _ =>
        if subName ts then some (.noun np, r') else
        -- `every copula $C$ with maximal correlation $R=R(C)$`
        match readFormula ts with
        | some (.chain (.id x) [(.eq, .app (.id y) _)]) => if x == y then some (.noun np, r') else none
        -- `every prime $p\equiv1\pmod4$`: the variable, and its congruence
        | some (m@(.chain (.id x) [(.equiv, _)])) =>
          -- (`every prime $p$ with $p\equiv1\pmod4$`: the noun phrase before `with`)
          let base := match np.dropLast.reverse with
            | .w w :: rest => if w == w!"with" then rest.reverse else np.dropLast ++ [.m [.id x]]
            | _ => np.dropLast ++ [.m [.id x]]
          some (.many [.noun base, .ifCond m], r')
        | _ =>
          -- `every copula $C$ with $C^\top=C$`: a condition on the variable
          let withAt := np.findIdx? fun c => match c with | .w v => v == w!"with" | _ => false
          match withAt with
          | some i =>
            match np.drop (i + 1), np[i - 1]? with
            | [.m _], some (.m v) =>
              if i ≥ 2 && (v.length == 1 || subName v) then
                -- `with $φ$, $ψ$, or $χ$`: one of the conditions
                match orTail 6 r' [] with
                | some (tl, r'') => some (.noun (np ++ tl), r'')
                | none => some (.noun np, r')
              else none
            | _, _ => none
          | none => none
    | _, _ => none) <|>
  (do
    -- `every convergent sequence $(a_n)$ of real numbers [with $a_n\to0$]`: a sequence's
    -- variable before the noun's words of its terms
    let (np, r') := npUpTo (r.length + 1) r []
    let ws := np.takeWhile fun c => match c with | .w _ | .p 45 => true | _ => false
    if ws.isEmpty then none
    let .m v :: .w o :: post := np.drop ws.length | none
    if o != w!"of" || !seqParenName v then none
    let words := post.takeWhile fun c => match c with | .w w => w != w!"with" && w != w!"such" && w != w!"that" | .p 45 => true | _ => false
    if words.isEmpty then none
    some (.noun np, r')) <|>
  (do
    -- `every random variable $X$ with finite mean`, `every group $G$ of odd order`, `every
    -- integer $n$ of the form $4k+1$`: the variable, then a modifier
    let (np, r') := npUpTo (r.length + 1) r []
    let ws := np.takeWhile fun c => match c with | .w _ | .p 45 => true | _ => false
    if ws.isEmpty then none
    let .m [x] :: post@(.w p :: _) := np.drop ws.length | none
    if !(match x with | .id _ => true | .cmd c => isLetterName c | _ => false) then none
    if ![w!"with", w!"without", w!"of", w!"in", w!"on", w!"over", w!"at", w!"from"].contains p then none
    if !(post.all fun c => match c with
        | .w w => w != w!"and" && w != w!"such" && w != w!"that" && w != w!"which"
        | .p 45 => true
        | .m _ => true
        | _ => false) then none
    -- (a formula only after a word, as the object of the modifier)
    if (post.zip (post.drop 1)).any (fun (a, b) => match a, b with | .m _, .m _ => true | _, _ => false) then none
    some (.noun np, r')) <|>
  (do
    -- `every integer $n$ that is not prime`: the variable, then a relative clause of
    -- modifiers (a modifier may precede it, `every integer $n$ greater than $1$ that is …`)
    let (np, r') := npUpTo (r.length + 1) r []
    let ws := np.takeWhile fun c => match c with | .w _ | .p 45 => true | _ => false
    if ws.isEmpty then none
    let .m v :: post := np.drop ws.length | none
    let isVar := match v with | [.id _] | [.cmd _] => true | _ => subName v
    if !isVar then none
    let i ← (List.range post.length).find? fun i => match (post[i]? : Option Chunk), (post[i + 1]? : Option Chunk) with
      | some (.w t), some (.w a) => (t == w!"that" || t == w!"which") && (a == w!"is" || a == w!"are")
      | _, _ => false
    let rel := post.drop (i + 2)
    if rel.isEmpty then none
    -- (words of modifiers only: no second verb, no conditions)
    if rel.any (fun c => match c with
        | .w w => [w!"is", w!"are", w!"has", w!"have", w!"such", w!"for", w!"then", w!"there", w!"we", w!"where"].contains w
        | _ => false) then none
    if (post.take i).any (fun c => match c with
        | .w w => [w!"is", w!"are", w!"has", w!"have", w!"such", w!"for", w!"then", w!"there", w!"we", w!"where", w!"that", w!"which"].contains w
        | _ => false) then none
    some (.noun np, r')) <|>
  (do
    -- `every real number $x$ that dominates $2$`: the variable, then a clause with another
    -- verb than `is` (a verb that the article defines)
    let (np, r') := npUpTo (r.length + 1) r []
    let ws := np.takeWhile fun c => match c with | .w _ | .p 45 => true | _ => false
    if ws.isEmpty then none
    let .m v :: .w t :: .w a :: post := np.drop ws.length | none
    let isVar := match v with | [.id _] | [.cmd _] => true | _ => subName v
    if !isVar || !(t == w!"that" || t == w!"which") then none
    let no := [w!"is", w!"are", w!"has", w!"have", w!"such", w!"for", w!"then", w!"there", w!"we", w!"where", w!"that",
      w!"which", w!"and", w!"the", w!"a", w!"an"]
    if no.contains a then none
    if !(post.all fun c => match c with
        | .w w => !no.contains w
        | .m _ | .p 45 => true
        | _ => false) then none
    some (.noun np, r')) <|>
  (do
    -- `every graph $G$ on $n$ vertices`, `every matrix $A$ of size $n\times n$`: the variable,
    -- then a phrase with numbers (a modifier of the vocabulary with arguments)
    let (np, r') := npUpTo (r.length + 1) r []
    let ws := np.takeWhile fun c => match c with | .w _ => true | _ => false
    match np.drop ws.length with
    | .m v :: .w p :: post =>
      let isVar := match v with | [.id _] | [.cmd _] => true | _ => subName v
      if ws.isEmpty || !isVar || [w!"satisfies", w!"obeys", w!"is", w!"are", w!"has", w!"have", w!"such", w!"there",
          w!"we", w!"and", w!"for", w!"where", w!"which", w!"that"].contains p then none else
      if !post.any (fun c => match c with | .m _ => true | _ => false) then none else
      -- (`with $φ$` alone is a condition, read above)
      if p == w!"with" && post.length == 1 then none else
      some (.noun np, r')
    | _ => none) <|>
  (do
    -- `for every $x$`, `for all $x$ and $y$ with $x<y$`: letters alone
    let (ts, r') ← mathChunk r
    -- (`every $k$-regular graph $G$`: a formula of the noun, `everyLead`)
    if (match r' with | .p 45 :: _ => true | _ => false) then none
    let (vs, d) ← bareBinder ts
    let d := match sharedSet ts r' with | some y => Math.alone (Math.shared y) | none => d
    some (withBind (.every vs d) r'))

/-- `every $k$-regular graph $G$`, `every $n\times n$ matrix $A$`: a formula before the noun
(the argument of a modifier of the vocabulary), then a binder of `everyOne`. -/
def everyLead (r : List Chunk) : Option (Bind × List Chunk) :=
  match r with
  | .m t :: .p 45 :: rest@(.w _ :: _) =>
    match everyOne rest with
    | some (.noun np, r') => some (.noun ([.m t, .p 45] ++ np), r')
    | _ => none
  | .m t :: rest@(.w _ :: _) =>
    if !t.contains (.cmd w!"times") then none else
    match everyOne rest with
    | some (.noun np, r') => some (.noun (.m t :: np), r')
    | _ => none
  | _ => none

/-- The variables that a binder of a `for every` list binds, as far as its words show them:
those of a formula binder and of the first formula of a noun phrase. -/
def shallowVars (b : Bind) : List Codes :=
  let one (b : Bind) : List Codes := match b with
    | .every vs _ => vs
    | .noun np => match np.find? (fun c => match c with | .m _ => true | _ => false) with
      | some (.m ts) => ((splitVars ts).map (·.map toksName) <|> (binderMath ts).map (·.1)).getD [toksName ts]
      | _ => []
    | _ => []
  match b with
  | .many bs => bs.flatMap one
  | b => one b

/-- Whether a letter alone behind `and`, `$b$` of `for every integer $a>0$ and $b$`, is one of which the noun phrase before it may say what it is: a noun in the
plural, or one with a bound on its letter, for a number or for an object that has a letter like the first one (`every set $A\subseteq\mathbb{R}$ and $B$`, not `… and $x$`).
Then it is not a real number of its own. -/
def nounBefore (b : Bind) (next : List MTok) : Bool :=
  let name (ts : List MTok) : Codes := match ts.head? with | some (.id v) => v | some (.cmd c) => [92] ++ c | _ => []
  let ofPhrase (np : List Chunk) : Bool := match np.reverse with
    | .m ts :: .w w :: rest =>
      -- (`all functions $f\colon A\to B$ and $x$`: a map with its signature, and a number)
      if (readSig ts).isSome then false else
      let real : Bool := w == w!"reals" || ((w == w!"number" || w == w!"numbers") && match rest with | [] => true | .w r :: _ => r == w!"real" | _ => false)
      let number : Bool := [w!"integer", w!"prime", w!"number", w!"divisor", w!"natural", w!"rational"].contains w
      !real && (pluralNounWord w || (ts.any (fun t => (Math.relOf t).isSome) && (number || besideLetters (name ts) (name next))))
    | _ => false
  plainName next && match b with
    | .noun np => ofPhrase np
    | .many bs => match bs.getLast? with
      | some (.noun np) => ofPhrase np
      | _ => false
    | _ => false

/-- Further binders: `and every NP $y$`, `and $y\in B$`. A formula after `and` about
variables that the list has already bound (`for every integer $x$ with $x>1$ and $x<5$`) is
a condition on them, not a new variable with the same letter. -/
def everyMore : Nat → List Chunk → List Bind → List Bind × List Chunk
  | 0, cs, acc => (acc.reverse, cs)
  | f + 1, cs, acc =>
    let seen := acc.flatMap fun b => shallowVars b ++ namedBy b
    match (do
        let r ← kw [w!"and"] cs
        let (ts, r') ← mathChunk r
        some (Bind.ifCond (← rangeOn seen ts), r')) with
    | some (b, r) => everyMore f r (b :: acc)
    | none =>
    if (match acc, cs with | prev :: _, .w w :: .m b :: _ => w == w!"and" && nounBefore prev b | _, _ => false) then (acc.reverse, cs) else
    let next := (kw [w!"and", w!"every"] cs <|> kw [w!"and", w!"each"] cs <|> kw [w!"and", w!"all"] cs <|>
      (do let r ← kw [w!"and"] cs; match r with | .m _ :: _ => some r | _ => none) <|>
      (do let r ← punct 44 cs; kw [w!"and", w!"every"] r))
    -- `For all integers $N\ge2$, all maps $u$ and all $p\in H$`, `For every $k$, every $N$ and every $x$`: where the list goes on or
    -- the clause begins after the binder (not `For every $n$, all roots of $p_n$ are real.`, `For every $x\in A$, every $y\in A$ satisfies …`)
    let viaAll : Option (Bind × List Chunk) := do
      let r ← punct 44 cs
      let r ← kw [w!"all"] r <|> kw [w!"every"] r <|> kw [w!"each"] r <|> kw [w!"and", w!"all"] r <|> kw [w!"and", w!"each"] r
      let (b, r') ← everyOne r <|> everyLead r
      let goesOn := match r' with
        | .p 44 :: _ => true
        | .w w :: _ => w == w!"and" || verbAfterBinder w
        | _ => false
      if goesOn then some (b, r') else none
    match (next.bind (fun r => everyOne r <|> everyLead r)) <|> viaAll with
    | some (b, r) => everyMore f r (b :: acc)
    | none => (acc.reverse, cs)

/-- The binders after `for every|each|all`: one, or several joined by `and [every]`. -/
def everyBinders (r : List Chunk) : Option (Bind × List Chunk) :=
  -- (a binder with conditions is itself several: they are flattened)
  let flat (b : Bind) : List Bind := match b with | .many bs => bs | _ => [b]
  match everyOne r <|> everyLead r with
  | some (b, r') =>
    match everyMore 4 r' [b] with
    | ([_], _) => some (b, r')
    | (bs, r'') => some (.many (bs.flatMap flat), r'')
  | none => none

/-- Where a phrase after `for some` goes on with a range of all objects, `$M>0$ and all $x\in A$`: the place of `and` (or of the comma before `all`), and the
place behind `all`. -/
def thenAllAt (r : List Chunk) : Option (Nat × Nat) :=
  let quant (w : Codes) : Bool := w == w!"all" || w == w!"every" || w == w!"each"
  (List.range r.length).findSome? fun i =>
    match (r[i]? : Option Chunk), (r[i + 1]? : Option Chunk), (r[i + 2]? : Option Chunk) with
    | some (.p 44), some (.w a), some (.w e) => if quant a then some (i, i + 2) else if a == w!"and" && quant e then some (i, i + 3) else none
    | some (.p 44), some (.w a), _ => if quant a then some (i, i + 2) else none
    | some (.w a), some (.w e), _ => if a == w!"and" && quant e then some (i, i + 2) else none
    | _, _, _ => none

/-- The binders after `for some`, each read by `one`: what there is, the range under it, and the rest. `for some $M>0$ and all $x\in A$` says that there is
one `M` for all the `x`. -/
def someBinders (one : List Chunk → Option (Bind × List Chunk)) (r : List Chunk) : Option (Bind × Option Bind × List Chunk) :=
  match thenAllAt r with
  | none => (one r).map fun (b, r') => (b, none, r')
  | some (i, j) => match one (r.take i ++ [.p 44]) with
    | some (b, [.p 44]) => match one (r.drop j) with
      | some (b', r') => some (b, some b', r')
      | none => none
    -- (the range ends before: `for some $k$ if $n$ is even, and all …`)
    | some (_, _) => (one r).map fun (b, r') => (b, none, r')
    | none => none

/-- `positive integers` after the variables `ts` of `$a,b$ are` (`be`), possibly with
conditions (`with $a<b$`): a binder for each variable (a sequence `x_1,\ldots,x_n` is one),
then the conditions. -/
def pluralNoun0 (ts : List MTok) (r : List Chunk) : Option (Bind × List Chunk) := do
  -- (two sequences, `$a_1,\ldots,a_n$ and $b_1,\ldots,b_n$`, apart by `;`)
  let seqPair : Option (List (List MTok)) :=
    match ts.findIdx? (· == .sym 59) with
    | some i =>
      let a := ts.take i
      let b := ts.drop (i + 1)
      if (seqVars a).isSome && (seqVars b).isSome then some [a, b] else none
    | none => none
  let vars ← seqPair <|> ((seqBound ts).map fun _ => [ts]) <|> splitVars ts
  let r := normIID r
  -- (a singular noun is read where its variable is)
  if (kw [w!"a"] r).isSome || (kw [w!"an"] r).isSome then none else
  -- (`$n\times n$ matrices`, `$k$-regular graphs`: a formula before the noun)
  -- (after adjectives too: `invertible $n\times n$ matrices`)
  let adjs := r.takeWhile fun c => match c with
    | .w w => ![w!"with", w!"such", w!"then", w!"and", w!"of", w!"in", w!"on"].contains w
    | _ => false
  let lead : List Chunk := match r.drop adjs.length with
    | .m t :: .p 45 :: .w _ :: _ => adjs ++ [.m t, .p 45]
    | .m t :: .w w :: _ => if t.contains (.cmd w!"times") || w == w!"times" then adjs ++ [.m t] else []
    | _ => []
  let r := r.drop lead.length
  -- (`independent $d$-dimensional random vectors`: a condition on all of them, before the formula)
  let (lead, psLead) : List Chunk × List Codes :=
    if lead.isEmpty then (lead, []) else
    let (a, ps) := collectiveWords 8 adjs
    (a ++ lead.drop adjs.length, ps)
  let ws := r.takeWhile fun c => match c with
    | .w w => w != w!"with" && w != w!"such" && w != w!"then" && w != w!"and"
    | .p 45 => true
    | _ => false
  let r1 := r.drop ws.length
  -- (`integers greater than $2$`: a bound of each)
  let bounds : List (List Codes × Rel) := [([w!"greater", w!"than", w!"or", w!"equal", w!"to"], .ge), ([w!"less", w!"than", w!"or", w!"equal", w!"to"], .le),
    ([w!"greater", w!"than"], .gt), ([w!"larger", w!"than"], .gt), ([w!"less", w!"than"], .lt), ([w!"smaller", w!"than"], .lt), ([w!"at", w!"least"], .ge), ([w!"at", w!"most"], .le)]
  let bounded : Option (List Chunk × List Bind × List Chunk) := match r1 with
    | .m t :: more => bounds.findSome? fun (p, rel) => do
      if ws.length ≤ p.length || (kw p (ws.drop (ws.length - p.length))).isNone then none
      let e ← readFormula t
      let vs ← vars.mapM fun v => match readFormula v with | some (.id n) => some (MT.id n) | _ => none
      some (ws.take (ws.length - p.length), vs.map fun v => .ifCond (.chain v [(rel, e)]), more)
    | _ => none
  let (ws, limits, r1) := bounded.getD (ws, [], r1)
  let relAt := (List.range ws.length).find? fun i => match (ws[i]? : Option Chunk), (ws[i + 1]? : Option Chunk) with
      | some (.w t), some (.w a) => (t == w!"that" || t == w!"which") && a == w!"are"
      | _, _ => false
  -- (`functions that are continuous on $[0,1]$`, `integers that are divisible by $n$`: the clause stands behind each variable, `function $f$ that is …`)
  let clause : Option (List Chunk × List Chunk × List Chunk) := match relAt with
    | some i =>
      if i == 0 then none else
      let stops := [w!"with", w!"such", w!"satisfying", w!"satisfy", w!"that", w!"which", w!"whose", w!"where", w!"for", w!"then", w!"let", w!"is", w!"are", w!"has",
        w!"have", w!"there", w!"we", w!"if"]
      let said := ((npUpTo (r.length + 1) r []).1.drop (i + 2)).takeWhile fun c => match c with | .w w => !stops.contains w | .p c => c == 45 | _ => true
      let said := (said.reverse.dropWhile fun c => match c with | .w w => w == w!"and" | _ => false).reverse
      -- (words alone stand before the noun, `continuous functions`)
      if !said.any fun c => match c with | .m _ => true | .w w => w == w!"and" | _ => false then none else
      let k := i + 2 + said.length
      some (ws.take i, (r.take k).drop i, r.drop k)
    | none => none
  -- (`points that are not collinear`: as `not collinear points`. `consecutive integers that are odd` are not said to be `consecutive odd integers`)
  let (ws, further) : List Chunk × List Chunk := match relAt with
    | some i => if i == 0 then (ws, []) else (ws.drop (i + 2) ++ ws.take i, if (collectiveWords 8 (ws.take i)).2.contains w!"consecutive" then [.w w!"that"] else [])
    | none => (ws, [])
  -- (`graphs on $n$ vertices`, `polynomials of degree $n$`: a phrase with a number after
  -- the noun, which follows the variable)
  let preps := [w!"on", w!"of", w!"in", w!"over", w!"to", w!"from", w!"at"]
  let prepAt := (ws.zipIdx.filter fun (c, _) => match c with | .w w => preps.contains w | _ => false).getLast?.map (·.2)
  let slotted : Option (List Chunk × List Chunk × List Chunk) := clause <|> match prepAt, r1 with
    | some i, .m t :: more =>
      if i == 0 then none else
      let after := more.takeWhile fun c => match c with
        | .w w => !([w!"with", w!"such", w!"then", w!"and", w!"satisfying", w!"that", w!"which", w!"whose", w!"where"].contains w)
        | _ => false
      some (ws.take i, ws.drop i ++ [.m t] ++ after, more.drop after.length)
    | _, _ => none
  if let some (head, tailPhrase, r2) := slotted then
    let (head, ps) := collectiveWords 8 head
    let ps := psLead ++ ps
    let together : List Bind ← if ps.isEmpty then some [] else (collectiveCond ps vars (lead ++ head ++ tailPhrase)).map ([.ifCond ·])
    let nouns := vars.map fun v => Bind.noun (lead ++ head ++ [.m v] ++ tailPhrase)
    return (match withConds r2 with
      | some (c, r3) => (.many (nouns ++ together ++ [.ifCond c]), r3)
      | none => (.many (nouns ++ together), r2))
  -- `distinct`, `relatively prime`: a condition on all of them
  let (ws, ps) := collectiveWords 8 ws
  let ps := psLead ++ ps
  -- `$v,w\in A$ are distinct`: the variables of their domain, together
  if ws.isEmpty then
    let c ← if ps.isEmpty then none else collectiveCond ps vars [.w w!"elements", .w w!"of", .m ((ts.dropWhile (· != .cmd w!"in")).drop 1)]
    let (vs, d) ← binderMath ts
    return (.many [.every vs d, .ifCond c], r1)
  -- `$f$ and $g$ be probability densities with finite mean`: words after the noun (a
  -- modifier of the vocabulary), said of each of them
  -- (also with formulas, `with mean $\mu$ and variance $\sigma^2$`; not `and let`)
  let rec postOf : Nat → List Chunk → List Chunk
    | 0, _ => []
    | k + 1, cs => match cs with
      | .w a :: rest@(.w n :: _) =>
        if a == w!"and" then (if n == w!"let" || n == w!"then" then [] else .w a :: postOf k rest)
        else if a == w!"then" || a == w!"such" then [] else .w a :: postOf k rest
      | .w a :: rest => if a == w!"and" || a == w!"then" || a == w!"such" then [] else .w a :: postOf k rest
      | .m t :: rest => .m t :: postOf k rest
      | .p 45 :: rest => .p 45 :: postOf k rest
      | _ => []
  let post : List Chunk := match r1 with
    | .w w :: .w _ :: _ =>
      if w != w!"with" then [] else postOf (r1.length + 1) r1
    | _ => []
  let r1 := r1.drop post.length
  let together : List Bind ← if ps.isEmpty then some limits else (collectiveCond ps vars (lead ++ ws ++ further ++ post)).map (.ifCond · :: limits)
  let nouns := vars.map fun v => Bind.noun (lead ++ ws ++ [.m v] ++ post)
  match withConds r1 with
  | some (c, r2) => some (.many (nouns ++ together ++ [.ifCond c]), r2)
  | none => some (.many (nouns ++ together), r1)


/-- The constants among the sides of a chain of numbers, `\pi` and `\infty` in `$\pi<x<y$`, and `e` at one of its ends, where it is Euler's number (`Compile.constantOfChain`), and not beside `c`, `d`, `f`
or `g`. `words`: those of the noun phrase that says what the letters are. A side that is no letter is `none`. -/
def chainConstants (words : List Codes) (sides : List (Option Codes)) : List Codes :=
  let vs := sides.filterMap id
  if !words.any [w!"number", w!"numbers", w!"integer", w!"integers", w!"real", w!"reals", w!"rationals", w!"irrationals", w!"naturals", w!"prime", w!"primes"].contains then [] else
  vs.filter fun v => [w!"\\pi", w!"\\infty"].contains v ||
    (v == w!"e" && (sides.head? == some (some v) || sides.getLast? == some (some v)) && !vs.any [w!"c", w!"d", w!"f", w!"g"].contains)

/-- `positive integers` after the variables of `$a,b$ are` (`pluralNoun0`); and after a chain
of inclusions, `Let $K\subseteq L\subseteq M$ be fields`: a binder for each variable, then the
chain as a condition on them. -/
def pluralNoun (ts : List MTok) (r : List Chunk) : Option (Bind × List Chunk) :=
  pluralNoun0 ts r <|> (do
    let m ← readFormula ts
    let .chain (.id a) rels := m | none
    if rels.isEmpty || !(rels.all fun (rel, _) => rel == .subset) then none
    let names ← rels.mapM fun (_, y) => match y with | .id b => some b | _ => none
    let vs := a :: names
    let joined : List MTok := (vs.map fun v => [MTok.id v]).intersperse [MTok.sym 44] |>.flatten
    let (b, r') ← pluralNoun0 joined r
    let bs := match b with | .many bs => bs | b => [b]
    some (.many (bs ++ [.ifCond m]), r'))
/-- Does a further formula follow (`, $ψ$`, `, and $χ$`, `and $χ$`)? -/
def moreFormulas (r : List Chunk) : Bool :=
  let r := (punct 44 r).getD r
  let r := (kw [w!"and"] r).getD r
  match r with
  | .m _ :: _ | .d _ _ :: _ => true
  | _ => false

/-- Sentence-initial binders: `For every $x\in A$,` `For $x\in A$,` `For a NP,`
`For every NP $x$,` `On $I$,`. -/
def binder (cs : List Chunk) : Option (Bind × List Chunk) :=
  match (kw [w!"for", w!"every"] cs <|> kw [w!"for", w!"each"] cs), kw [w!"for", w!"all"] cs with
  | some r, _ | none, some r =>
    everyBinders r
  | none, none =>
    match kw [w!"for", w!"a"] cs, kw [w!"for", w!"an"] cs with
    | some r, _ | none, some r =>
      let np := r.takeWhile (fun c => match c with | .p 44 => false | _ => true)
      -- (`For a graph $G$ let …`: up to the verb after the letter, where the comma is left out)
      let np := match (List.range np.length).find? (fun i => match (np[i]? : Option Chunk), ((if i == 0 then none else np[i - 1]?) : Option Chunk) with
          | some (.w w), some (.m _) => verbAfterBinder w
          | _, _ => false) with
        | some i => np.take i
        | none => np
      some (.noun np, r.drop np.length)
    | none, none =>
      match kw [w!"for"] cs with
      | some r => sufficientBinder r <|> postSufficient r <|> (do
          let (ts, r') ← mathChunk r
          let b ← smallBinder ts
          some (b, r')) <|> (do
          -- `For real numbers $x$ and $y$,`: several objects of a plural noun, as `For all …`
          match r with
          | .w q :: _ =>
            if q == w!"some" then none
            let (b, r') ← everyBinders r
            match b with
            | .many (_ :: _ :: _) => some (b, r')
            -- (`For real numbers $x<y$,`: a chain of them)
            | .many [.noun np] => if (match np.getLast? with | some (.m ts) => (chainLetters ts).isSome | _ => false) then some (b, r') else none
            | _ => none
          | _ => none) <|> do
        let (ts, r') ← mathChunk r
        let (vs, dom) ← binderMath ts
        match moreAnd (namedBy (.every vs dom)) 4 r' [] with
        | ([], _) =>
          -- `For $x\in A$ with $φ$ and $y\in B$ [with $ψ$]`: each with its condition
          (match condBinders 4 [] r [] with
          | some (bs, r'') =>
            if (bs.filter fun b => match b with | .every _ _ => true | _ => false).length ≥ 2 then some (.many bs, r'')
            else some (withBind (.every vs dom) r')
          | none => some (withBind (.every vs dom) r'))
        | (bs, r'') =>
          -- `For $x\in A$ and $y\in B$ with $φ$`: a condition on them
          match withConds r'' with
          | some (c, r3) => some (.many (.every vs dom :: bs ++ [.ifCond c]), r3)
          | none => some (.many (.every vs dom :: bs), r'')
      | none =>
        match kw [w!"on"] cs with
        | some r => do
          let (m, r') ← formula r
          some (.on m, r')
        | none =>
          match kw [w!"if"] cs <|> kw [w!"whenever"] cs <|> kw [w!"provided", w!"that"] cs with
          | some r =>
            -- `If $n$ is sufficiently large,`
            postSufficient r <|>
            -- `If $a,b$ are positive integers,`, `If $a$ and $b$ are …`,
            -- `If $a_1,\ldots,a_k$ are nonnegative integers with $φ$,`
            (do
              let (ts, r1) ← joinedVars r
              let r2 ← kw [w!"are"] r1
              let (b, r3) ← pluralNoun ts r2
              if (punct 44 r3).isNone then none else some (.hyp b, r3)) <|>
            -- `If $C$ is an LTD copula,`: as `For an LTD copula $C$,`
            (do
              let (ts, r1) ← mathChunk r
              -- (`If $n_0$ is a positive integer,`: a name with a subscript)
              let v ← match ts with | [.id _] => some ts | _ => if subName ts then some ts else none
              let r2 ← kw [w!"is", w!"a"] r1 <|> kw [w!"is", w!"an"] r1
              let ws := r2.takeWhile (fun c => match c with | .w _ | .p 45 => true | _ => false)
              if ws.isEmpty || (punct 44 (r2.drop ws.length)).isNone then none
              else some (.hyp (.noun (ws ++ [.m v])), r2.drop ws.length)) <|>
            -- `If $p$ is a prime with $p>3$,`: as `For a prime $p$ with $p>3$,`
            (do
              let (ts, r1) ← mathChunk r
              let v ← match ts with | [.id _] => some ts | _ => if subName ts then some ts else none
              let r2 ← kw [w!"is", w!"a"] r1 <|> kw [w!"is", w!"an"] r1
              let ws := r2.takeWhile (fun c => match c with | .w w => w != w!"with" | .p 45 => true | _ => false)
              let r3 ← kw [w!"with"] (r2.drop ws.length)
              let .m φ :: r4 := r3 | none
              if ws.isEmpty || (punct 44 r4).isNone then none
              some (.hyp (.noun (ws ++ [.m v, .w w!"with", .m φ])), r4)) <|>
            -- `If $f$ is a continuous function on $[a,b]$,`: as `For a continuous function $f$ on
            -- $[a,b]$,` (the noun's words, then its complements with their formulas)
            (do
              let (ts, r1) ← mathChunk r
              let x ← match ts with | [.id x] => some x | _ => none
              let r2 ← kw [w!"is", w!"a"] r1 <|> kw [w!"is", w!"an"] r1
              let np := r2.takeWhile (fun c => match c with | .p 44 | .p 46 => false | _ => true)
              let rest := r2.drop np.length
              if (punct 44 rest).isNone then none
              -- (one noun phrase: no clause after `and`, `or`, no verb)
              if np.any (fun c => match c with
                | .w w => [w!"and", w!"or", w!"is", w!"are", w!"not", w!"then", w!"if", w!"has", w!"such"].contains w
                | _ => false) then none
              -- (a word before the first formula, and a preposition before each formula)
              match np.head? with
              | some (.w _) => pure ()
              | _ => none
              -- (a domain after `on`; not a complement after `of`, `to`, `with`: `If $x$ is a fixed
              -- point of $f$,` is a hypothesis about `x`, which a sentence before may bind)
              let preps := [w!"on"]
              if !(np.any fun c => match c with | .m _ => true | _ => false) then none
              if !((List.range np.length).all fun i => match (np[i]? : Option Chunk) with
                | some (.m _) => match (if i == 0 then none else np[i - 1]?) with
                  | some (.w p) => preps.contains p
                  | _ => false
                | _ => true) then none
              some (.hyp (.noun (withVarAt np x)), rest)) <|>
            -- `If $K\subseteq X$ is compact,`, `If $x\in A$ is positive,`: as `For a compact subset
            -- $K$ of $X$,` (a subset, an element of the set; a hypothesis where the letter is bound)
            (do
              let (ts, r1) ← mathChunk r
              let (v, noun, dom) ← match ts with
                | [.id v, .cmd c, .id d] =>
                  if c == w!"subseteq" || c == w!"subset" then some (v, w!"subset", d)
                  else if c == w!"in" then some (v, w!"element", d) else none
                | _ => none
              let r2 ← kw [w!"is"] r1
              let ws := r2.takeWhile (fun c => match c with | .w _ | .p 45 => true | _ => false)
              if ws.isEmpty || (punct 44 (r2.drop ws.length)).isNone then none
              if ws.any (fun c => match c with
                | .w w => [w!"a", w!"an", w!"the", w!"not", w!"in", w!"of", w!"on", w!"at", w!"and", w!"or"].contains w
                | _ => false) then none
              some (.hyp (.noun (ws ++ [.w noun, .w w!"of", .m [.id dom], .m [.id v]])), r2.drop ws.length)) <|>
            (do
              let (m, r') ← formula r
              -- (`If $n$ is even,`: a clause, read as a hypothesis later)
              if (kw [w!"is"] r').isSome || (kw [w!"are"] r').isSome then none else
              -- `If $x>0$ and $y>x$,`: both conditions
              let rec more : Nat → MT → List Chunk → Option (MT × List Chunk)
                | 0, m, r => some (m, r)
                | f + 1, m, r =>
                  match kw [w!"and"] r with
                  | some r1 =>
                    match formula r1 with
                    | some (m2, r2) =>
                      if (kw [w!"is"] r2).isSome || (kw [w!"are"] r2).isSome then none
                      else more f (andOf m m2) r2
                    | none => some (m, r)
                  | none => some (m, r)
              let (m, r') ← more 4 m r'
              -- `If $φ$ for every $x\in A$,`: the condition binds its own variable
              match (do
                  let r1 ← kw [w!"for", w!"every"] r' <|> kw [w!"for", w!"all"] r' <|> kw [w!"for", w!"each"] r'
                  let (ts, r2) ← mathChunk r1
                  let (vs, d) ← binderMath ts
                  if (punct 44 r2).isNone then none else some (Bind.ifCond (.quant true vs d m), r2)) with
              | some res => some res
              | none =>
                -- (`If $f$ attains a maximum on $U$, …`: a verb after the formula begins a
                -- clause, read as a hypothesis later)
                match r' with
                | .w w :: _ => if w == w!"then" then some (.ifCond m, r') else none
                | _ => some (.ifCond m, r'))
          | none => none

inductive Subj where
  | math (m : MT)
  | its (name : List Codes)
  deriving Repr, Inhabited, Lean.ToExpr

inductive Obj where
  | math (m : MT)
  | named (name : List Codes) (m : Option MT)
  deriving Repr, Inhabited, Lean.ToExpr

inductive RelPart where
  | has (m : MT)
  | pred (phrase : List Codes) (obj : Obj)
  deriving Repr, Inhabited, Lean.ToExpr

/-- Monotonicity of a map: `non-increasing`, `non-decreasing`, `strictly increasing`,
`strictly decreasing`. (A plain `increasing` is ambiguous between the first two
readings, so the grammar does not read it.) -/
inductive Mono where
  | nonincreasing | nondecreasing | increasing | decreasing
  deriving Repr, Inhabited, DecidableEq, Lean.ToExpr

/-- `non-increasing`, `non-decreasing`, `strictly increasing`, `strictly decreasing`. -/
def monoWord (cs : List Chunk) : Option (Mono × List Chunk) :=
  ((kw [w!"non"] cs >>= punct 45 >>= kw [w!"increasing"]).map (Mono.nonincreasing, ·)) <|>
  ((kw [w!"nonincreasing"] cs).map (Mono.nonincreasing, ·)) <|>
  ((kw [w!"non"] cs >>= punct 45 >>= kw [w!"decreasing"]).map (Mono.nondecreasing, ·)) <|>
  ((kw [w!"nondecreasing"] cs).map (Mono.nondecreasing, ·)) <|>
  ((kw [w!"strictly", w!"increasing"] cs).map (Mono.increasing, ·)) <|>
  ((kw [w!"strictly", w!"decreasing"] cs).map (Mono.decreasing, ·))

inductive Clause where
  | fact (f : MT)
  | holds (f : MT)
  | exactlyOne (noun : List Codes) (v : Codes) (cond sat : MT)
  | onlyWith (s : Subj) (noun : List Codes) (conds : List MT) (var : Option Codes)
  | every (vars : List Codes) (dom body : MT)
  | extremum (isMax : Bool) (fv : MT) (s : Subj) (rels : List RelPart)
  | increases (f dom cod : MT)
  | deriv (d : MT) (positive : Bool) (cond : MT)
  | noOther (noun : List Codes) (x : MT) (isMax : Bool)
  | pred (s : Subj) (phrase : List Codes) (obj : Obj)
  | sends (map f g : MT)
  | onlyAttains (x : MT)
  /-- `φ`, possibly `for every x∈A`, possibly `with equality only at x=a`. -/
  | scoped (f : MT) (vars : List Codes) (dom : Option MT) (equalityAt : Option MT)
  /-- `every NP satisfies|obeys φ [for all $u,v\in A$]`. -/
  | everyNP (np : List Chunk) (body : MT) (inner : List Bind)
  /-- `the maximum V of F is attained only by S[, at which φ][, which RELS]`; without
  `of F` (`the minimum V only by S`), `F` is the function of the preceding extremum. -/
  | extremumOf (isMax : Bool) (value : MT) (f : Option MT) (s : Subj) (at_ : Option MT) (rels : List RelPart)
  /-- `both maps F and G are strictly increasing`. -/
  | increasing (maps : List MT)
  /-- `$a$ and $b$ are nonincreasing on $D$`: functions of one variable (after their
  parameters), monotone on `D`. -/
  | monoFns (fns : List MT) (dom : MT) (mono : Mono)
  /-- `$φ$ for $ψ$` with a condition `ψ` (`$a(v)=c$ for $v\ge\frac12$`): about variables
  bound before, the hypothesis `ψ`; otherwise its free variables range over the numbers
  with `ψ`. -/
  | forCond (f cond : MT)
  /-- `the first|second ranges over B`: the image of a map of the preceding sentence. -/
  | ranges (which : Nat) (target : MT)
  /-- `the maximum X [and the minimum Y] of F over all NOUNS $C$ with φ are each
  attained by exactly one NOUN`: each value is the extremum of `F` over the
  elements with `φ`, attained by exactly one of them. -/
  | extremaOver (items : List (Bool × MT)) (f : MT) (noun : List Codes) (v : Codes) (cond : MT)
  /-- `equality holds exactly on $S$` (after an inequality `a ≥ b` for every `x` in
  a domain): for every such `x`, `a = b` exactly when `x ∈ S`. -/
  | equalityOn (s : MT)
  /-- `equality holds exactly when $φ$`: for every `x`, `a = b ↔ φ`. -/
  | equalityWhen (φ : MT)
  /-- `if $φ$, CLAUSE`: the clause under the hypothesis `φ` about variables
  that are already bound. -/
  | ifThen (cond : MT) (c : Clause)
  /-- `if CLAUSE, [then] CLAUSE`: the clause under a hypothesis that is itself a clause
  about variables that are already bound (`if $n$ is even`, `if $a$ and $b$ are
  relatively prime`). -/
  | ifClause (hyp c : Clause)
  /-- `$X$ is ADJ, ADJ [on $A$] and ADJ`: standard properties of a number, of a set
  of points of the plane, of a real function (on its domain, or on `A`), of a
  quantity of functions on the unit square, or of a class of them. -/
  | adjectives (s : MT) (adjs : List (List Codes × Option MT))
  /-- `Both constants are sharp.`, `The bound is sharp.`: each inequality `a ≤ b` of
  the preceding claim about every element of a domain cannot be improved: for every
  `ε > 0`, some element has `b - a < ε`. `count`: 1 for `the constant`, 2 for `both constants`, 0 for `the constants`. -/
  | sharp (count : Nat)
  /-- `$x$ is NAME[, NAME] and|or NAME`: notions the article defines (`disj`: `or`). -/
  | notions (s : MT) (names : List (List Codes)) (disj : Bool)
  /-- `every NP is NAME [and|or NAME]`. -/
  | everyIs (np : List Chunk) (names : List (List Codes)) (disj : Bool)
  /-- `every NP is MOD`, a modifier after the noun (`every vertex of $G$ is of even degree`,
  `every element of $G$ is of order $2$`). -/
  | everyMod (np : List Chunk) (mod : List Chunk)
  /-- `$φ$ if and only if $ψ$`. -/
  | iff (p q : MT)
  /-- `$X$ is [not] a|an NP`, `$X$ is [not] ADJ [and ADJ]`: a noun or adjectives of the
  vocabulary, about `X`. -/
  | isA (s : MT) (np : List Chunk) (neg : Bool)
  /-- `there is $C>0$ such that CLAUSE`: an existential binder. -/
  | thereIs (b : Bind) (c : Clause)
  /-- `such that, for every $b\ge b_0$, CLAUSE`: the clause for every value of the binder. -/
  | under (b : Bind) (c : Clause)
  /-- `CLAUSE for every NP $x$`: the clause for every object the noun phrase
  describes. -/
  | forEveryNP (c : Clause) (np : List Chunk)
  /-- `there is [exactly one|a unique] NP [such that CLAUSE]`. -/
  | existsNP (np : List Chunk) (unique : Bool) (c : Option Clause)
  /-- `$K$ has exactly two ideals` (`at least`, `at most`): the number of objects that the
  noun phrase (in the singular) describes, compared with `k` (`mode` 0 exactly, 1 at least,
  2 at most). `first` is the reading tried before it: a modifier of the vocabulary
  (`with at least $2$ leaves`). -/
  | countNP (np : List Chunk) (mode : Nat) (k : Nat) (first : Option Clause)
  /-- `there exist NP, NP, and NP [satisfying DISPLAY] [such that CLAUSE, …]`: objects
  with the conditions. -/
  | existsNPs (nps : List (List Chunk)) (conds : List Clause)
  /-- The clause `a`, or `b` where `a` is not read (its noun phrase is not the vocabulary's):
  `$G$ contains an element of order $2$` (an element of `G`), `$I$ contains a rational
  number` (one contained in `I`). -/
  | firstOf (a b : Clause)
  /-- `there is no NP …`, `there are no NP, NP …`: no such objects exist. -/
  | noneExist (c : Clause)
  /-- `[the WORDS] $X$ is at most [the WORDS] $Y$` (at least, less than, greater than,
  equal to); either side may define its symbol (`the geometric mean $G\coloneqq\sqrt{ab}$`). -/
  | compare (lhs : MT) (rel : Rel) (rhs : MT)
  /-- The clause of `there is $Q=Q(\nu)$ such that CLAUSE`, in which `Q(\nu)` stands for
  `Q` (each pair: the name that states the dependence, and the symbol). -/
  | aliased (pairs : List (MT × MT)) (c : Clause)
  /-- `such that CLAUSE and CLAUSE`: both clauses. -/
  | both (cs : List Clause)
  /-- `CLAUSE if and only if CLAUSE`. -/
  | iffC (p q : Clause)
  /-- `CLAUSE or CLAUSE`. -/
  | orC (p q : Clause)
  /-- `exactly one of the following two statements holds:` with its two items: one of the
  clauses holds and the other does not. -/
  | xorC (p q : Clause)
  /-- `there are infinitely many NPs [such that CLAUSE]`, `CLAUSE for infinitely many NPs`:
  the numbers the noun phrase (and the clause) describe are not finitely many. -/
  | infinitelyMany (np : List Chunk) (c : Option Clause)
  /-- `there are exactly two NPs $x$ such that CLAUSE` (`at least`, `at most`): the number of the
  objects that the noun phrase and the clause describe, compared with `k` (`mode` as in
  `countNP`). -/
  | countSuch (np : List Chunk) (mode : Nat) (k : Nat) (c : Option Clause)
  /-- `the equation $E$ has no solution in NOUNs` (`kind` 0), `has a solution in NOUNs` (1),
  `has infinitely many solutions in NOUNs` (2): the unknowns of `E` (its letters that nothing
  binds), each one of the numbers of the noun phrase (plural words). -/
  | solutions (kind : Nat) (eq : MT) (np : List Chunk)
  /-- The false statement (`This is a contradiction.`): under hypotheses, that they
  cannot all hold. -/
  | absurd
  /-- `$\sup A$ exists`, `$A$ has a maximum`: the term is defined. -/
  | exists_ (m : MT)
  /-- `the statement holds for $E$`, in the proof of a result: the statement of the
  result, with the variable of the induction replaced by `E` (the hypothesis of an
  induction, or its conclusion for `n+1`). -/
  | stmtAt (e : MT)
  /-- `the statement holds for all smaller values [of $n$]`, `… for all integers less than
  $n$`: the statement for every value of the variable of the induction below it (`v`: the
  variable, if the sentence names it). -/
  | stmtBelow (v : Option Codes)
  /-- `$T$ fixes the constants` (the field `hilbert`): `T` maps every constant function to
  itself, as an element of `L^2`. -/
  | fixesConsts (op : MT)
  /-- `$T$ maps $A$ into itself|$B$ [with norm $r$] [, with norm at most $c$ on it]`: `T` maps
  the functions of `A` into `B`, and its norm on `A` is `r` (at most `c`: `(true, c)`). -/
  | mapsInto (op dom cod : MT) (norm : Option (Bool × MT))
  /-- `$T$ is $c$ times the identity on $A$`: `\lVert Tg-cg\rVert = 0` for the `g` of `A`. -/
  | timesId (op c dom : MT)
  /-- `$F$ depends only on the first $m$ terms`: a function of a sequence that depends only
  on its terms `1, …, m` (the field `hilbert`). -/
  | dependsFirst (f m : MT)
  /-- `$Q_{r^2}$ from Lemma~\ref{l} has $R=r$ and $D=0$`: the formulas about the object, a
  function written alone applied to it (`R` is `R(Q_{r^2})`); `from` names the result whose
  definitions the object uses. -/
  | hasProps (s : MT) (fromLabel : Option Codes) (ms : List MT)
  /-- `$T$ is a function of the first $n$ observations`: a statistic of the terms below `n`. -/
  | firstObs (f n : MT)
  /-- `$x$ VERBs [WORD] $y$`, `$x$ does not VERB $y$`, `$x$ VERBs`: a verb that the article
  defines (`We say that $x$ dominates $y$ if …`), said of `s` and, if the verb has one, of
  its object. `base`: the words are as after `to` (`does not dominate`, `$x$ and $y$
  dominate`), else as after a singular subject. Whether the article defines the verb is known
  where the clause is compiled; other words are prose. -/
  | verb (s : MT) (words : List Codes) (o : Option MT) (neg base : Bool)
  /-- `every NP VERBs …`, `some NP VERBs …`, `no NP VERBs …`, `not every NP VERBs …` (`q`:
  `every`, `some`, `no`, `notevery`): a clause whose subject is a noun phrase before a verb
  that the article defines. Which word is that verb is known where the clause is compiled:
  `cs` are the chunks after the quantifier. Other words are prose. -/
  | npVerb (q : Codes) (cs : List Chunk)
  /-- What `stmtAt` stands for, once the proof is known: the clauses `stmt` of the
  statement, under the hypotheses `hyps` of the result that speak about its variable
  `v`, with `v` replaced by `e`. The grammar does not produce it. -/
  | inst (v : Codes) (e : MT) (hyps stmt : List Clause)
  /-- A condition on `letters` that has been read already, the `k`-th of `St.readBefore`: an assumption about a letter that a later sentence introduces
  anew (`Compile.forgetOlder`). The grammar does not produce it. -/
  | known (k : Nat) (letters : List Codes)
  deriving Repr, Inhabited, Lean.ToExpr

/-- `$x_1,\ldots,x_n$ are ADJ`: each term `x_i` of the sequence, for the integers `i` of
its range, is as the words say. -/
def seqEach (ts : List MTok) (ws : List Chunk) : Option Clause := do
  let (x, _, lo, hi) ← seqVars ts
  -- (a name that is no variable of the article, and not an existential threshold `@…`)
  let i := w!"i@"
  some (.under (.every [i] (.setOf (.id i) (.id w!"\\mathbb{Z}") [.chain lo [(.le, .id i), (.le, hi)]]))
    (.isA (.sub (.id x) (.id i)) ws false))

/-- A clause with the citations that justify it, its own binders
(`…, and for $b\in B$, CLAUSE`) and the definitions of a trailing `where`
(`…, where $g(x)\coloneqq x-1$`). -/
structure CClause where
  cites : List Codes
  clause : Clause
  binds : List Bind := []
  defs : List MT := []
  /-- Definitions of a trailing `for $F(x)=e$` (`We have $\beta(C)=K_F(C)$ for $F(x)=…$`):
  they are made before the clauses of the sentence and are local to it. -/
  forDefs : List MT := []
  deriving Repr, Inhabited

/-- `the kernel of $\varphi$`, `the order of $G$`, `the distance between $x$ and $y$`
before a verb: a notion of the vocabulary with its arguments, as the formula
`@the(WORDS, ARGS)` (each word a `text`, each argument a formula, in their order), which the
elaboration looks up among the notions. -/
def notionSubj (cs : List Chunk) (obj : Bool := false) : Option (MT × List Chunk) := do
  let r ← kw [w!"the"] cs
  let verbs : List Codes := [w!"is", w!"are", w!"divides", w!"equals", w!"satisfies", w!"has", w!"lies",
    w!"belongs", w!"contains", w!"coincides", w!"does", w!"can", w!"exceeds", w!"agrees", w!"holds"]
  -- (a hyphen before a word, `the number of $k$-element subsets of …`, and the commas of a list
  -- of formulas ending in `and`, `the multinomial coefficient of $n$ over $a$, $b$ and $c$`,
  -- are words of the notion)
  let rec listOf : Nat → List Chunk → Bool
    | 0, _ => false
    | f + 1, .m _ :: .p 44 :: r => listOf f r
    | _ + 1, .m _ :: .w a :: .m _ :: _ => a == w!"and"
    | _, _ => false
  -- (as an object, `and` before a formula and a verb begins the next clause: `$W$ is equal to
  -- the tensor product of the objects $X$ and $Y$ and $V$ is equal to …`, `$r$ lies in the
  -- spectrum of $a$ over $R$ and $s$ lies in …`; the arguments of a notion that `and` joins are
  -- not followed by a verb)
  let rec bodyOf : Nat → List Chunk → List Chunk
    | 0, _ => []
    | f + 1, .w w :: r =>
      if verbs.contains w then [] else
      if obj && w == w!"and" && (match r with | .m _ :: .w v :: _ => verbs.contains v | _ => false) then [] else
      .w w :: bodyOf f r
    | f + 1, .m t :: r => .m t :: bodyOf f r
    | f + 1, .p 45 :: r@(.w v :: _) =>
      if v == w!"th" || v == w!"st" || v == w!"nd" || v == w!"rd" then [] else .p 45 :: bodyOf f r
    | f + 1, .p 44 :: r => if listOf (r.length + 1) r then .p 44 :: bodyOf f r else []
    | _, _ => []
  let body := bodyOf (r.length + 1) r
  let rest := r.drop body.length
  -- (an object, `… divides the order of $G$`, ends the sentence or a clause)
  match rest with
  | .w _ :: _ => pure ()
  | [] | .p _ :: _ => if !obj then none
  | _ => none
  let items ← body.mapM fun (c : Chunk) => match c with
    | .w w => some (MT.text (lower w))
    | .m ts => readFormula ts
    | .p p => some (MT.text [p])
    | _ => none
  -- (`the exponential function`, `the derivative of the sine function`: a function of the
  -- vocabulary by its name, without an argument)
  let named := items.length ≥ 2 && (match items.getLast? with | some (.text w) => w == w!"function" | _ => false) &&
    items.all fun m => match m with | .text _ => true | _ => false
  if named then return (.app (.id w!"@the") items, rest)
  -- (at least one word before the first argument, and an argument)
  if !(items.any fun m => match m with | .text _ => false | _ => true) then none
  -- (`the $n$th prime number`: an ordinal number first)
  let ordinalLead := match items with
    | .text _ :: _ => false
    | _ :: .text w :: _ => w == w!"th" || w == w!"st" || w == w!"nd" || w == w!"rd"
    | _ => false
  if ordinalLead then return (.app (.id w!"@the") items, rest)
  -- (a preposition before the first argument: `the number $c$ is …` names its object)
  let before := items.takeWhile fun m => match m with | .text _ => true | _ => false
  -- (`modulo` too: `the standard character modulo $n$ at $j$`)
  let preps : List Codes := [w!"of", w!"between", w!"from", w!"in", w!"on", w!"at", w!"over", w!"to", w!"with", w!"by", w!"modulo"]
  if !(before.any fun m => match m with | .text w => preps.contains w | _ => false) then none
  match items.head? with
  | some (.text _) => pure ()
  | _ => none
  some (.app (.id w!"@the") items, rest)

def subj (cs : List Chunk) : Option (Subj × List Chunk) :=
  match cs with
  | .m _ :: _ => do let (m, r) ← formula cs; some (.math m, r)
  | .w v :: r =>
    -- (`the function $f(x)=|x|$ is differentiable at $0$`: the map `x\mapsto|x|`; `the
    -- function $x\mapsto x^2$`, `the map $f$`: the formula)
    let fnSubj : Option (Subj × List Chunk) := do
      let r1 ← kw [w!"the", w!"function"] cs <|> kw [w!"the", w!"map"] cs
      let (m, r2) ← formula r1
      let m := match m with
        | .chain (.app (.id _) [.id x]) [(.eq, e)] => MT.mapsto (.id x) e
        | _ => m
      some (.math m, r2)
    if v == w!"the" then fnSubj <|> (notionSubj cs).map fun (m, r) => (.math m, r) else
    if v == w!"its" then
      let ws := r.takeWhile (fun c => match c with
        | .w u => !([w!"is", w!"which", w!"attains"].contains u) | _ => false)
      some (.its (ws.filterMap (fun c => match c with | .w w => some w | _ => none)), r.drop ws.length)
    else none
  | _ => none

def obj (cs : List Chunk) : Option (Obj × List Chunk) :=
  match cs with
  | .m _ :: _ => do let (m, r) ← formula cs; some (.math m, r)
  | .w v :: r =>
    if v == w!"the" then
      let name := r.takeWhile (fun c => match c with | .w _ => true | _ => false)
      let words := name.filterMap fun c => match c with | .w w => some w | _ => none
      let r' := r.drop name.length
      match formula r' with
      | some (m, r'') => some (.named words (some m), r'')
      | none => some (.named words none, r')
    else none
  | _ => none

/-- `has $φ$` or `is <words> of OBJ` (relative clause parts joined by `and`). -/
def relParts : Nat → List Chunk → List RelPart → Option (List RelPart × List Chunk)
  | 0, _, _ => none
  | f + 1, cs, acc =>
    let one : Option (RelPart × List Chunk) :=
      match kw [w!"has"] cs with
      | some r => do let (m, r') ← formula r; some (.has m, r')
      | none => do
        let r ← kw [w!"is"] cs
        let (phrase, r') ← wordsUntil [w!"of"] 8 r []
        let r'' ← kw [w!"of"] r'
        let (o, r3) ← obj r''
        some (.pred phrase o, r3)
    match one with
    | some (p, r) =>
      match kw [w!"and"] r with
      | some r' => relParts f r' (p :: acc)
      | none => some ((p :: acc).reverse, r)
    | none => none

def nounWords (cs : List Chunk) : Option (List Codes × List Chunk) :=
  wordsUntil [w!"with", w!"other"] 6 cs []

/-- A formula or a display. -/
def formulaOrDisplay (cs : List Chunk) : Option (MT × List Chunk) :=
  formula cs <|> (do let (m, _, r) ← display cs; some (m, r))

/-- Ordinal words for anaphora (`the first`, `the second`). -/
def ordinal (w : Codes) : Option Nat :=
  if w == w!"first" then some 0 else if w == w!"second" then some 1
  else if w == w!"third" then some 2 else none

/-- Map formulas joined by `and` (`$f$ and $g$`). -/
def mapList : Nat → List Chunk → List MT → Option (List MT × List Chunk)
  | 0, _, _ => none
  | f + 1, cs, acc => do
    let (m, r) ← formula cs
    match kw [w!"and"] r with
    | some r' => mapList f r' (m :: acc)
    | none => some ((m :: acc).reverse, r)

/-- The standard adjectives: each pattern of words (a hyphen may join them) with
the adjective it spells. A longer pattern comes before the patterns it starts with.
`increasing` and `decreasing` alone are not read: they are used both for the strict
and for the weak property. -/
def wAdjectives : List (List Codes × List Codes) :=
  let u := [w!"with", w!"respect", w!"to", w!"uniform", w!"convergence"]
  let same (ws : List Codes) := (ws, ws)
  [ ([w!"lower", w!"semicontinuous"] ++ u, [w!"lower", w!"semicontinuous"] ++ u),
    ([w!"lower", w!"semi", w!"continuous"] ++ u, [w!"lower", w!"semicontinuous"] ++ u),
    ([w!"upper", w!"semicontinuous"] ++ u, [w!"upper", w!"semicontinuous"] ++ u),
    ([w!"upper", w!"semi", w!"continuous"] ++ u, [w!"upper", w!"semicontinuous"] ++ u),
    ([w!"continuous"] ++ u, [w!"continuous"] ++ u),
    ([w!"compact"] ++ u, [w!"compact"] ++ u),
    ([w!"closed"] ++ u, [w!"closed"] ++ u),
    same [w!"lower", w!"semicontinuous"], ([w!"lower", w!"semi", w!"continuous"], [w!"lower", w!"semicontinuous"]),
    same [w!"upper", w!"semicontinuous"], ([w!"upper", w!"semi", w!"continuous"], [w!"upper", w!"semicontinuous"]),
    same [w!"continuously", w!"differentiable"],
    same [w!"affine"],
    ([w!"lipschitz", w!"continuous"], [w!"lipschitz"]), same [w!"lipschitz"],
    same [w!"strictly", w!"increasing"], same [w!"strictly", w!"decreasing"],
    same [w!"strictly", w!"convex"], same [w!"strictly", w!"concave"],
    same [w!"nondecreasing"], ([w!"non", w!"decreasing"], [w!"nondecreasing"]),
    same [w!"nonincreasing"], ([w!"non", w!"increasing"], [w!"nonincreasing"]),
    same [w!"nonnegative"], ([w!"non", w!"negative"], [w!"nonnegative"]),
    same [w!"nonpositive"], ([w!"non", w!"positive"], [w!"nonpositive"]),
    -- (of matrices: before `positive`, which they start with)
    same [w!"positive", w!"definite"], same [w!"positive", w!"semidefinite"],
    ([w!"positive", w!"semi", w!"definite"], [w!"positive", w!"semidefinite"]),
    same [w!"positive"], same [w!"negative"], same [w!"zero"],
    -- (of a number or a real function what the word alone says)
    same [w!"strictly", w!"positive"], same [w!"strictly", w!"negative"],
    same [w!"compact"], same [w!"convex"], same [w!"concave"], same [w!"centrally", w!"symmetric"],
    same [w!"continuous"], same [w!"differentiable"], same [w!"injective"], same [w!"bounded"],
    same [w!"closed"], same [w!"open"], same [w!"connected"], same [w!"holomorphic"] ]

/-- Adjectives that are read here only with a domain (`constant on $I$`): alone, the
vocabulary reads them (`uniformly continuous`, Mathlib's `UniformContinuous`). -/
def wAdjectivesOn : List (List Codes) :=
  [[w!"uniformly", w!"continuous"], [w!"constant"], [w!"strictly", w!"monotone"], [w!"monotone"],
   [w!"riemann", w!"integrable"], [w!"lebesgue", w!"integrable"], [w!"integrable"], [w!"increasing"], [w!"decreasing"],
   [w!"bounded", w!"above"], [w!"bounded", w!"below"], [w!"nowhere", w!"zero"], [w!"even"], [w!"odd"]]

/-- Exact words, where a hyphen may join two of them (`non-decreasing`). -/
def kwH : List Codes → List Chunk → Option (List Chunk)
  | [], cs => some cs
  | w :: ws, .w v :: cs =>
    if v != w then none else
    match ws, cs with
    | _ :: _, .p 45 :: cs' => kwH ws cs'
    | _, _ => kwH ws cs
  | _ :: _, _ => none

def adjective (cs : List Chunk) : Option (List Codes × List Chunk) :=
  -- (a set follows, `integrable on $A$`: not `integrable on the marked subbox`, `integrable on $A$ for the vector measure $\nu$`,
  -- which the vocabulary has as phrases)
  let onSet (r : List Chunk) : Bool := match kw [w!"on"] r >>= formula with
    | some (_, .w f :: .w t :: _) => !(f == w!"for" && t == w!"the")
    | some _ => true
    | none => false
  -- (`bounded above on $D$` before `bounded`)
  (wAdjectivesOn.findSome? fun pat => (kwH pat cs).bind fun r => if onSet r then some (pat, r) else none) <|>
  wAdjectives.findSome? fun (pat, a) => (kwH pat cs).map (a, ·)

/-- `ADJ, ADJ [on $A$] and ADJ`. -/
def adjectiveList : Nat → List Chunk → List (List Codes × Option MT) →
    Option (List (List Codes × Option MT) × List Chunk)
  | 0, _, _ => none
  | f + 1, cs, acc => do
    let (a, r) ← adjective cs
    let (on, r) := match kw [w!"on"] r >>= formula with
      | some (m, r') => (some m, r')
      | none => (none, r)
    let acc := (a, on) :: acc
    let next := (punct 44 r >>= fun r' => (kw [w!"and"] r').getD r' |> some) <|> kw [w!"and"] r
    match next with
    | some r' =>
      if (adjective r').isSome then adjectiveList f r' acc else some (acc.reverse, r)
    | none => some (acc.reverse, r)

/-- Words that end the name of a notion. -/
def notionStops : List Codes :=
  [w!"if", w!"and", w!"or", w!"for", w!"of", w!"on", w!"by", w!"with", w!"then", w!"is", w!"are",
   w!"in", w!"to", w!"at", w!"from", w!"whenever", w!"where", w!"when", w!"since", w!"a", w!"an",
   w!"the", w!"every", w!"each", w!"all", w!"called", w!"not", w!"so", w!"whereas", w!"as", w!"both",
   w!"either", w!"neither"]

/-- The name of a notion: words and hyphens (`left-tail decreasing`, the hyphen as `-`). -/
def nameWords : Nat → List Chunk → List Codes → List Codes × List Chunk
  | 0, cs, acc => (acc.reverse, cs)
  | f + 1, .w v :: cs, acc =>
    if notionStops.contains v then (acc.reverse, .w v :: cs) else nameWords f cs (v :: acc)
  | f + 1, .p 45 :: cs, acc =>
    if acc.isEmpty then ([], .p 45 :: cs) else nameWords f cs (w!"-" :: acc)
  | _, cs, acc => (acc.reverse, cs)

/-- `$f$ is [not] NP`. `np`, the words after `not`, may also be an adjective with its domain, `$f$ is not increasing on $D$`: the negation of
`$f$ is increasing on $D$`, unless the vocabulary has a phrase with these words. Not `zero`: `not zero on $D$` may mean nowhere zero there. -/
def isNP (f : MT) (np : List Chunk) (neg : Bool) : Clause :=
  let plain := Clause.isA f np neg
  if !neg then plain else match adjective np with
    | some (a, r) => match kw [w!"on"] r >>= formula with
      | some (d, []) => if a == [w!"zero"] then plain else .firstOf plain (.noneExist (.adjectives f [(a, some d)]))
      | _ => plain
    | none => plain

/-- The predicates of `is not prime and not even`, `is not prime or not even`, each with a `not` of its own (`np`: the words after the first `not`), and
whether `and` joins them. In a relative clause the second `not` may be one of its verb (`is not a number that is prime and not even`). -/
def notMembers (np : List Chunk) : Option (Bool × List (List Chunk)) :=
  let word (cs : List Chunk) (i : Nat) : Codes := match (cs[i]? : Option Chunk) with | some (.w w) => w | _ => []
  let splits (cs : List Chunk) (i : Nat) : Bool := (word cs i == w!"and" || word cs i == w!"or") && word cs (i + 1) == w!"not"
  if np.any fun c => match c with | .w w => [w!"that", w!"which", w!"such", w!"where", w!"whose"].contains w | _ => false then none else
  let rec parts : Nat → List Chunk → List (List Chunk)
    | 0, cs => [cs]
    | f + 1, cs => match (List.range cs.length).find? (splits cs) with
      | some i => cs.take i :: parts f (cs.drop (i + 2))
      | none => [cs]
  let joins := ((List.range np.length).filter (splits np)).map (word np)
  let ms := parts np.length np
  if joins.isEmpty || !joins.all (· == joins.headD []) || ms.any (·.isEmpty) then none else some (joins.headD [] == w!"and", ms)

/-- The end of a clause: the period, a comma, or a trailing citation. -/
def clauseEnd (cs : List Chunk) : Bool :=
  isEnd cs || (punct 44 cs).isSome || (kw [w!"by"] cs >>= cite).isSome

/-- A word after `and $x$` with which a phrase of the vocabulary goes on (`with coefficients $p$
and $q$ and exponent $n$`), rather than the verb of a new clause. -/
def phraseGoesOn (v : Codes) : Bool :=
  [w!"and", w!"or", w!"with", w!"from", w!"to", w!"at", w!"in", w!"on", w!"of", w!"up"].contains v

/-- A list of the arguments of a phrase goes on after a comma (`with kernel $K$, right-hand side
$g$ and parameter $\lambda$`): words, a formula, `and` and a word follow it. -/
def listContinues (cs : List Chunk) : Bool :=
  -- (`with payoffs $a$, $b$, $c$ and $d$`: formulas separated by commas, then `and` and the last,
  -- which no verb follows)
  let verbs := [w!"is", w!"are", w!"has", w!"have", w!"satisfies", w!"satisfy", w!"equals", w!"holds",
    w!"hold", w!"lies", w!"lie", w!"belongs", w!"divides", w!"does", w!"do", w!"can", w!"converges"]
  -- (formulas that state something, `$I_0(u)=1$ and $J(u)=2$`, are claims, not arguments)
  let term (ts : List MTok) : Bool := match readFormula ts with
    | some (.chain _ (_ :: _)) => false
    | some _ => true
    | none => false
  let rec formulas : Nat → List Chunk → Bool
    | 0, _ => false
    | f + 1, .p 44 :: .m ts :: r => term ts && formulas f r
    | _, .w a :: .m ts :: r =>
      a == w!"and" && term ts && (match r with
        | .w v :: _ => !verbs.contains v
        | _ => true)
    | _, _ => false
  match cs with
  | .p 44 :: .m ts :: r => term ts && formulas (r.length + 1) r
  | .p 44 :: rest =>
    let ws := rest.takeWhile fun c => match c with | .w _ | .p 45 => true | _ => false
    let stop := [w!"and", w!"so", w!"which", w!"where", w!"whereas", w!"then", w!"since", w!"hence",
      w!"that", w!"for", w!"i", w!"respectively", w!"thus", w!"while", w!"but", w!"or"]
    !ws.isEmpty && (match ws.head? with | some (.w w) => !stop.contains w | _ => false) &&
      (match rest.drop ws.length with
       | .m _ :: .w a :: .w _ :: _ => a == w!"and"
       | _ => false)
  | _ => false

/-- The chunks up to the end of a clause. -/
def untilClauseEnd : Nat → List Chunk → List Chunk → Option (List Chunk × List Chunk)
  | 0, _, _ => none
  | f + 1, cs, acc =>
    -- `and` before a formula starts the next clause (`$7$ is prime and $9$ is …`)
    let nextClause := match cs with
      -- (not `and $2$-regular`: a formula and a hyphen begin an adjective)
      | .w _ :: .m _ :: .p 45 :: .w _ :: _ => false
      -- (a formula that a word follows, `and $9$ is …`, or that states something, `and
      -- $x>0$`; not the last argument of a phrase, `collinear with $B$ and $C$.`)
      | .w w :: .m ts :: rest =>
        w == w!"and" && (match rest with
          -- (`with coefficients $p$ and $q$ and exponent $n$`: the phrase goes on)
          | .w v :: _ => !phraseGoesOn v
          | _ => match readFormula ts with
            | some (.chain _ (_ :: _)) => true
            | some _ => false
            | none => true)
      -- (`… and that $g$ is …`, in an assumption)
      | .w w :: .w t :: _ => w == w!"and" && t == w!"that"
      | _ => false
    if (clauseEnd cs && !listContinues cs) || (nextClause && !acc.isEmpty) then some (acc.reverse, cs) else
    match cs with
    | [] => none
    | c :: r => untilClauseEnd f r (c :: acc)

/-- `$x\in A$ [with $φ$] [and all $y\in B$ …]`: the binders written as formulas after `for
all`, the first of them outermost, each with its condition; also letters alone (`$x$ and $y$`). -/
def mathBinders : Nat → List Chunk → List Bind → Option (List Bind × List Chunk)
  | 0, _, _ => none
  | f + 1, cs, acc => do
    let (ts, r1) ← mathChunk cs
    let (vs, d, r1) ← (binderMath ts).map (fun (vs, d) => (vs, d, r1)) <|> (do
      let (ts, r1) := match r1 with
        | .w a :: .m us :: r2 => if a == w!"and" && (lettersAlone us).isSome then (ts ++ [.sym 44] ++ us, r2) else (ts, r1)
        | _ => (ts, r1)
      let (vs, d) ← bareBinder ts
      some (vs, d, r1))
    let (b, r2) : Bind × List Chunk := match (do
        let r ← kw [w!"with"] r1 <|> kw [w!"such", w!"that"] r1
        let (m, r') ← formula r
        some (m, r')) with
      | some (φ, r') => (.many [.every vs d, .ifCond φ], r')
      | none => (.every vs d, r1)
    match kw [w!"and", w!"all"] r2 <|> kw [w!"and", w!"every"] r2 <|> kw [w!"and", w!"each"] r2 <|>
        kw [w!"and", w!"for", w!"all"] r2 <|> kw [w!"and", w!"for", w!"every"] r2 with
    | some r3 => mathBinders f r3 (b :: acc)
    | none => some ((b :: acc).reverse, r2)

/-- Words with which a statement goes on that has a condition of its own. -/
def ownCondition (cs : List Chunk) : Bool := match cs with
  | .w w :: _ => [w!"for", w!"if", w!"iff", w!"whenever", w!"when", w!"unless", w!"provided"].contains w
  | _ => false

/-- Further ranges `and $y\ge1$` after `$φ$ for $x\ge1$`, of the letters `known` of `φ` and of the ranges before them: conditions of `φ` as the first
one. A formula with a condition of its own (`$f(x)\ge0$ for $x\ge0$ and $x\le1$ for …`) or about something else (`… for $x\ge0$ and $f(0)=0$`) is the
next statement. A range with other words after it is not read. -/
def moreRanges : Nat → List Codes → MT → List Chunk → Option (MT × List Chunk)
  | 0, _, _, _ => none
  | k + 1, known, c, r =>
    match (do
        let (ts, r2) ← kw [w!"and"] r >>= mathChunk
        some (← rangeOn known ts, r2)) with
    | none => some (c, r)
    | some (c', r2) =>
      if clauseEnd r2 || (kw [w!"and"] r2).isSome then moreRanges k (known ++ MT.names 64 c') (.land c c') r2
      else if ownCondition r2 then some (c, r) else none

/-- What stands after `whenever`, where it is more than one formula (`Notation.standardForms` writes `for` before one alone): `$ψ$ and $χ$`,
`$ψ$ or $χ$`, `$ψ$, $χ$, and $ω$`, up to the end of the clause. All of them are the condition. -/
def wheneverCond (cs : List Chunk) : Option (MT × List Chunk) := do
  let states (m : MT) : Bool := match m with
    | .chain _ (_ :: _) | .lor _ _ | .land _ _ | .lnot _ | .quant _ _ _ _ | .conj _ => true
    | _ => false
  let rec list : Nat → MT → List Chunk → Option (MT × List Chunk)
    | 0, _, _ => none
    | k + 1, m, r => match (punct 44 r >>= kw [w!"and"]) <|> kw [w!"and"] r with
      | some r1 => do
        let (q, r2) ← formula r1
        if states q && clauseEnd r2 then some (.land m q, r2) else none
      | none => do
        let (q, r2) ← punct 44 r >>= formula
        if states q then list k (.land m q) r2 else none
  let (m, r) ← formula cs
  if !states m then none
  -- (`$φ$ whenever $ψ$ and $χ$ whenever $ω$`: two statements)
  let next : Bool := (((punct 44 r >>= kw [w!"and"]) <|> kw [w!"and"] r) >>= formula).any (ownCondition ·.2)
  if next then return (m, r)
  match r with
  | .p 44 :: .m _ :: _ => list 8 m r
  | _ => do
    let (m, r) ← formulaJoin cs
    if clauseEnd r then some (m, r) else none

/-- Nouns on `-ing`: a formula after them is their letter (`every subring $S$ of $R$`), while a formula after another word on `-ing` is its object
(`every set containing $x$`). -/
def ingNouns : List Codes := [w!"subring", w!"semiring", w!"subsemiring", w!"string", w!"mapping", w!"embedding", w!"covering", w!"ordering",
  w!"matching", w!"coloring", w!"colouring", w!"labeling", w!"labelling", w!"tiling", w!"packing", w!"pairing", w!"crossing", w!"grading", w!"lifting",
  w!"splitting", w!"building", w!"numbering", w!"drawing"]

/-- Words with an object: a formula after them is the object, and not the letter of the noun phrase (`divisor of $a$`, `integer greater than $a$`,
`set containing $x$`). -/
def objectWord (w : Codes) : Bool :=
  takesObject w || w == w!"form" || (w.length > 4 && w.drop (w.length - 3) == w!"ing" && !ingNouns.contains w)

/-- The first formula of a noun phrase that is not a part of an adjective (`$p$-group`), and whether it is the object of the word before it or the letter
of another noun phrase inside this one (`divisor of an integer $n$`). -/
def npFormula (np : List Chunk) : Option (List MTok × Bool) := do
  let i ← (List.range np.length).find? fun i => (match (np[i]? : Option Chunk) with | some (.m _) => true | _ => false) &&
    !(match (np[i + 1]? : Option Chunk) with | some (.p 45) => true | _ => false)
  let .m ts := (← np[i]?) | none
  some (ts, insideArticle np i || i > 0 && (match (np[i - 1]? : Option Chunk) with | some (.w w) => objectWord w | _ => false))

/-- The letters that a noun phrase gives its object: `$x$` in `element $x$ of $S$` and `integer $x>0$`, `$x$` and `$y$` in `pair $(x,y)$`, none in
`divisor of $a$`. -/
def npLetters (np : List Chunk) : List MTok := match npFormula np with
  | some (ts, false) =>
    let own := ts.takeWhile fun t => (Math.relOf t).isNone && t != .sym 58 && t != .cmd w!"colon" && t != .cmd w!"in"
    own.filter fun t => match t with | .id _ => true | .cmd _ => own.length == 1 | _ => false
  | _ => []

/-- The letters that a formula behind a noun gives to objects: those in front of its relation, `x` and `y` in `$x,y>0$` and `$(x,y)\in A$`, `f` in
`$f\colon A\to B$`, `a` in `$a_1,\dots,a_n$`. -/
def headNames (ts : List MTok) : List Codes :=
  let ids := ts.filterMap fun t => match t with | .id v => some v | _ => none
  let ts' := match ts with | .sym 40 :: r => r | _ => ts
  let left := ts'.takeWhile fun t => (Math.relOf t).isNone && t != .sym 58 && t != .cmd w!"colon" && t != .cmd w!"in" && t != .sym 40 && t != .sym 41
  ((.sym 44 :: left).zip left).filterMap (fun (a, b) => match a, b with | .sym 44, .id v => some v | _, _ => none) ++
    (((binderMath ts).map (·.1)).getD []).filter ids.contains

/-- Verbs of a statement about objects, each with its form for one object and its form for several. The other lists of such verbs, here and in
`Natural`, are made of these pairs. -/
def statementVerbForms : List (Codes × Codes) := [(w!"is", w!"are"), (w!"does", w!"do"), (w!"has", w!"have"), (w!"satisfies", w!"satisfy"),
  (w!"holds", w!"hold"), (w!"contains", w!"contain"), (w!"lies", w!"lie"), (w!"belongs", w!"belong"), (w!"divides", w!"divide"),
  (w!"equals", w!"equal"), (w!"exceeds", w!"exceed"), (w!"exists", w!"exist"), (w!"converges", w!"converge"), (w!"diverges", w!"diverge"),
  (w!"tends", w!"tend"), (w!"vanishes", w!"vanish"), (w!"admits", w!"admit"), (w!"attains", w!"attain"), (w!"commutes", w!"commute"),
  (w!"generates", w!"generate"), (w!"intersects", w!"intersect")]

/-- Both forms of these verbs. -/
def statementVerbs : List Codes := statementVerbForms.flatMap fun f => [f.1, f.2]

/-- Whether a word is such a verb wherever it stands (`equal` is also an adjective, `integer equal to $2$`). -/
def isStatementVerb (w : Codes) : Bool := w != w!"equal" && statementVerbs.contains w

/-- Whether the word `w` before the word `next` is such a verb (`equal to` is an adjective). -/
def isVerbBefore (w next : Codes) : Bool := statementVerbs.contains w && !(w == w!"equal" && next == w!"to")

/-- Whether the words of a noun phrase go on as a statement about its object, `$y\in B$ is negative` (not behind `that`, `whose` and the like). -/
def phraseStates (np : List Chunk) : Bool :=
  (np.takeWhile fun c => match c with | .w w => ![w!"that", w!"which", w!"whose", w!"where", w!"such", w!"who"].contains w | _ => true).any fun c =>
    match c with | .w w => isStatementVerb w | _ => false

/-- The letters that the phrase at the start of a clause gives its object: `n` in `every integer $n$ satisfies …`. -/
def Clause.objectLetters : Clause → List MTok
  | .everyNP np _ _ | .everyIs np _ _ | .everyMod np _ => npLetters np
  | .every vs _ _ => vs.map fun v => match v with | 92 :: c => .cmd c | _ => .id v
  | .exactlyOne _ v _ _ => [.id v]
  | .existsNP np _ _ | .noneExist (.existsNP np _ _) | .infinitelyMany np _ | .countSuch np _ _ _ | .thereIs (.noun np) _ => npLetters np
  | .existsNPs nps _ | .noneExist (.existsNPs nps _) => nps.flatMap npLetters
  | _ => []

/-- Whether the range after a clause (`for every integer $k<n$`, `for all $x\in A$, all $y\in B$ and …`) names one of the letters `vs`. -/
def rangeNames (vs : List MTok) : List Chunk → Bool
  | [] => false
  | c :: rest => match c with
    | .p 46 | .p 59 => false
    | .p 44 => (match rest with
        | .w a :: .w b :: _ => [w!"all", w!"every", w!"each"].contains (if a == w!"and" then b else a)
        | .w a :: _ => [w!"all", w!"every", w!"each"].contains a
        | _ => false) && rangeNames vs rest
    | .m ts | .d ts _ => vs.any ts.contains || rangeNames vs rest
    | _ => rangeNames vs rest

/-- Whether a clause starts with a phrase about each object of a kind, or about how many of them there are: `every integer $n$ satisfies …`, `exactly one
integer $n$ satisfies …`. -/
def Clause.startsWithEvery : Clause → Bool
  | .everyNP .. | .everyIs .. | .everyMod .. | .every .. | .exactlyOne .. => true
  | _ => false

/-- Whether the range after a clause says that there is something: `for some integer $k$`, `for infinitely many integers $k$`, `for all sufficiently
large $n$`, `if $n$ is sufficiently large`. -/
def saysThereIs (r : List Chunk) : Bool :=
  let after (ps : List (List Codes)) : List Chunk := (ps.findSome? fun p => kw p r).getD []
  (kw [w!"for", w!"some"] r).isSome || (kw [w!"for", w!"infinitely", w!"many"] r).isSome ||
    (sufficientBinder (after [[w!"for", w!"all"], [w!"for", w!"every"], [w!"for", w!"each"], [w!"for"]])).isSome ||
    (postSufficient (after [[w!"for"], [w!"if"], [w!"whenever"], [w!"provided", w!"that"], [w!"provided"], [w!"as", w!"long", w!"as"]])).isSome

/-- Whether a clause ends with the condition on the objects that there are: `there is an integer $n$ such that …`, `there is no integer $n$ satisfying …`.
A range after it is one of the condition (`there is an integer $n$ satisfying $n>k$ for all integers $k<5$`: one `n` for all the `k`). -/
def Clause.endsInCondition : Nat → Clause → Bool
  | 0, _ => false
  | f + 1, c => match c with
    | .thereIs _ _ | .existsNP _ _ (some _) | .existsNPs _ (_ :: _) | .infinitelyMany _ (some _) | .countSuch _ _ _ (some _) => true
    | .noneExist c | .aliased _ c => c.endsInCondition f
    | _ => false

/-- The letters that a phrase after a clause binds (`for every open subset $V$ of $Y$`, `for
some integer $k$`, `for large enough $n$`, `if $n$ is sufficiently large`): those of the first formula of the phrase. -/
def trailingVars (r : List Chunk) : List Codes :=
  -- (those that the formula introduces, `$u,w\in X$`, `$i\ge n$`: not the set, not the bound)
  let introduced (ts : List MTok) : List Codes := match binderMath ts with
    | some (vs, _) => vs
    | none => (ts.takeWhile fun t => match t with
        | .cmd n => ![w!"in", w!"le", w!"leq", w!"ge", w!"geq", w!"ne", w!"neq", w!"subseteq", w!"subset", w!"colon", w!"mid"].contains n
        | .sym c => ![58, 60, 61, 62].contains c
        | _ => true).filterMap fun t => match t with | .id v => some v | _ => none
  let first (r1 : List Chunk) : List Codes := match r1.find? fun c => match c with | .m _ => true | _ => false with
    | some (.m ts) => introduced ts
    | _ => []
  match kw [w!"for", w!"every"] r <|> kw [w!"for", w!"all"] r <|> kw [w!"for", w!"each"] r <|>
      kw [w!"for", w!"any"] r <|> kw [w!"for", w!"some"] r <|> kw [w!"for", w!"infinitely", w!"many"] r <|> kw [w!"for", w!"sufficiently"] r <|>
      kw [w!"for", w!"large", w!"enough"] r <|> kw [w!"for", w!"small", w!"enough"] r with
  | some r1 => first r1
  | none =>
    match kw [w!"for"] r <|> kw [w!"if"] r <|> kw [w!"whenever"] r <|> kw [w!"provided", w!"that"] r <|> kw [w!"provided"] r <|> kw [w!"as", w!"long", w!"as"] r with
    | some r1 => if (postSufficient r1).isSome then first r1 else []
    | none => []

/-- Whether the range `r` behind `$φ$ whenever $ψ$` is one of the condition alone, since `φ` does not name its letter: `$f(0)=0$ whenever $f(x)>0$ for sufficiently small
$x>0$`. Not where `ψ` bounds a letter of `φ` by the one of the range, `$a_n<1$ whenever $n>N$ for sufficiently large $N$`. -/
def Clause.rangesCondition (c : Clause) (r : List Chunk) : Bool := match c with
  | .forCond φ ψ =>
    let bounds (v : Codes) : Bool :=
      let other (a b : MT) : Bool := match a with | .id n => n != v && MT.mentions n 64 φ && MT.mentions v 64 b | _ => false
      match ψ with
      | .chain a [(_, b)] => other a b || other b a
      | _ => false
    (trailingVars (match r with | .p 44 :: r' => r' | _ => r)).any fun v => MT.mentions v 64 ψ && !MT.mentions v 64 φ && !bounds v
  | _ => false

/-- `CLAUSE for every|all|each NP`: a trailing noun-phrase binder (a binder written as
a formula, `for every $x\in A$`, belongs to the clause itself). -/
def rangeAfter (c : Clause) (r : List Chunk) : Clause × List Chunk :=
  if c.endsInCondition 4 || c.rangesCondition r then (c, r) else
  -- (`every integer $n$ satisfies $k<n+1$ for every integer $k<n$`: the range is about the object of the clause, and does not stand in front of it)
  if rangeNames c.objectLetters (match r with | .p 44 :: r' => r' | _ => r) then (c, r) else
  -- (`every integer $n$ satisfies $n<k$ for some integer $k$`, `for every integer $n$, $n<k$ for some integer $k$`: such a `k` for each `n`, and not one for
  -- all of them)
  if (c.startsWithEvery || (match c with | .under .. | .forEveryNP .. => true | _ => false)) && saysThereIs r then (c, r) else
  -- `CLAUSE for some $M>0$ and all $x\in A$`: one `M` for all the `x`
  match (do
      let r1 ← kw [w!"for", w!"some"] r
      let (b, some b', r2) ← someBinders everyBinders r1 | none
      if clauseEnd r2 then some (Clause.thereIs b (Clause.under b' c), r2) else none) with
  | some res => res
  | none =>
  -- `CLAUSE for some NP`: `$n=2k+1$ for some integer $k$`, there is such an object, with the
  -- clause
  match (do
      let r1 ← kw [w!"for", w!"some"] r
      let .w _ :: _ := r1 | none
      let (np, r2) ← untilClauseEnd 48 r1 []
      if (thenAllAt np).isSome then none
      if np.isEmpty || !(np.any fun ch => match ch with | .m _ => true | _ => false) then none
      some (Clause.thereIs (.noun np) c, r2)) with
  | some res => res
  | none =>
  -- `CLAUSE for some $x\in A$`, `CLAUSE for some $i$`
  match (do
      let r1 ← kw [w!"for", w!"some"] r
      let .m _ :: _ := r1 | none
      let (bs, r2) ← mathBinders 1 r1 []
      let [b] := bs | none
      if clauseEnd r2 then some (Clause.thereIs b c, r2) else none) with
  | some res => res
  | none =>
  -- `CLAUSE for infinitely many NPs $q$`
  match (do
      let r1 ← kw [w!"for", w!"infinitely", w!"many"] r
      let (np, r2) ← untilClauseEnd 48 r1 []
      if np.isEmpty then none else some (Clause.infinitelyMany np (some c), r2)) with
  | some res => res
  | none =>
  -- `CLAUSE for [all] sufficiently large $n$`
  match (do
      let r1 := (kw [w!"for", w!"all"] r <|> kw [w!"for", w!"every"] r <|> kw [w!"for", w!"each"] r).getD
        ((kw [w!"for"] r).getD [])
      let (b, r2) ← sufficientBinder r1
      if clauseEnd r2 then some (Clause.under b c, r2) else none) with
  | some res => res
  | none =>
  -- `CLAUSE for $n$ sufficiently large`, `… if|whenever|provided [that] $n$ is sufficiently large`
  match (do
      let r1 ← kw [w!"for"] r <|> kw [w!"if"] r <|> kw [w!"whenever"] r <|>
        kw [w!"provided", w!"that"] r <|> kw [w!"provided"] r <|> kw [w!"as", w!"long", w!"as"] r
      let (b, r2) ← postSufficient r1
      if clauseEnd r2 then some (Clause.under b c, r2) else none) with
  | some res => res
  | none =>
  -- (`$φ$ for all $s\in K$, all $t\in K$ and all $a\in V$`: the clause has taken the first
  -- binder, a formula; the list goes on after the comma)
  let contR : Option (List Chunk) := match r with
    | .p 44 :: .w q :: rest => if q == w!"all" || q == w!"every" || q == w!"each" then some rest else none
    | _ => none
  match kw [w!"for", w!"every"] r <|> kw [w!"for", w!"all"] r <|> kw [w!"for", w!"each"] r <|>
      kw [w!"for", w!"any"] r <|> contR with
  | some r2 =>
    -- `… for all integers $n$ and $m$`, `… for all integers $N\ge2$, all maps $u$ and all
    -- $p\in H$`: a list of binders after the clause, like the one in front of a clause (`everyBinders`): several
    -- letters of one noun, or binders after commas
    let listed : Option (Clause × List Chunk) := do
      -- (a list that begins with a formula, `for all $f\in\mathcal S$, all $g\in\mathcal F$
      -- and all $v\in V$`, where binders follow commas)
      let formulaFirst := match r2 with | .m _ :: _ => true | _ => false
      if !(match r2 with | .w _ :: _ | .m _ :: _ => true | _ => false) then none
      let (np0, r30) ← untilClauseEnd 48 r2 []
      let several := !formulaFirst && (List.range np0.length).any fun i =>
        match (np0[i]? : Option Chunk), (np0[i + 1]? : Option Chunk), (np0[i + 2]? : Option Chunk) with
        | some (.m _), some (.w a), some (.m _) => a == w!"and"
        | _, _, _ => false
      let quant (w : Codes) : Bool := w == w!"all" || w == w!"every" || w == w!"each"
      let commaList := match r30 with
        | .p 44 :: .w a :: .w e :: _ => quant a || (a == w!"and" && quant e)
        | .p 44 :: .w a :: _ => quant a
        | _ => false
      -- (binders after a comma inside the phrase, and several letters in one formula)
      let commaInside := (List.range np0.length).any fun i =>
        match (np0[i]? : Option Chunk), (np0[i + 1]? : Option Chunk), (np0[i + 2]? : Option Chunk) with
        | some (.p 44), some (.w a), some (.w e) => quant a || (a == w!"and" && quant e)
        | some (.p 44), some (.w a), _ => quant a
        | some (.w _), some (.m ts), _ => ts.length ≥ 3 && ts.all fun t => match t with
          | .id _ | .sym 44 => true
          | .cmd c => isLetterName c
          | _ => false
        | _, _, _ => false
      if !(several || commaList || commaInside || contR.isSome) then none
      -- (after a comma, `all` and `each` as `every`)
      let rec norm : Nat → List Chunk → List Chunk
        | 0, cs => cs
        | _, [] => []
        | f + 1, .p 44 :: .w a :: .w e :: rest =>
          if a == w!"and" && quant e then .p 44 :: .w a :: .w w!"every" :: norm f rest
          else if quant a then .p 44 :: .w w!"every" :: norm f (.w e :: rest)
          else .p 44 :: norm f (.w a :: .w e :: rest)
        | f + 1, .p 44 :: .w a :: rest =>
          if quant a then .p 44 :: .w w!"every" :: norm f rest else .p 44 :: norm f (.w a :: rest)
        | f + 1, c0 :: rest => c0 :: norm f rest
      let r2n := norm (r2.length + 1) r2
      -- (at the end of the sentence, like in front of a comma, a noun phrase ends)
      let atEnd : Option (Clause × List Chunk) := do
        let .p 46 ← r2n.getLast? | none
        let (b, r3) ← everyBinders (r2n.dropLast ++ [.p 44])
        if !(match r3 with | [.p 44] => true | _ => false) then none
        some (Clause.under b c, [.p 46])
      atEnd <|> (do
        let (b, r3) ← everyBinders r2n
        if !clauseEnd r3 then none
        -- (to the end of the list: no further binder after a comma)
        if (match r3 with | .p 44 :: .w a :: _ => a == w!"every" | _ => false) then none
        some (Clause.under b c, r3))
    if let some res := listed then res else
    if contR.isSome then (c, r) else
    match r2 with
    | .w _ :: _ =>
      match untilClauseEnd 48 r2 [] with
      | some (np, r3) =>
        -- `for every NP and every NP`: the first binds first
        let rec split : Nat → List Chunk → List Chunk → List (List Chunk) → List (List Chunk)
          | 0, _, cur, acc => (cur.reverse :: acc).reverse
          | _ + 1, [], cur, acc => (cur.reverse :: acc).reverse
          | f + 1, .w a :: .w e :: rest, cur, acc =>
            if a == w!"and" && (e == w!"every" || e == w!"all" || e == w!"each" || e == w!"any") && !cur.isEmpty then
              split f rest [] (cur.reverse :: acc)
            else split f (.w e :: rest) (.w a :: cur) acc
          | f + 1, c0 :: rest, cur, acc => split f rest (c0 :: cur) acc
        let nps := split (np.length + 1) np [] []
        -- `each of the ten coefficients $A\in S$`: the words describe the members of `S`
        let nps := nps.map fun np => match np with
          | .w o :: .w t :: rest =>
            if o == w!"of" && t == w!"the" then
              match rest.dropWhile (fun c => match c with | .w _ => true | _ => false) with
              | [.m ts] => if (binderMath ts).isSome && rest.length ≥ 2 then [Chunk.m ts] else np
              | _ => np
            else np
          | _ => np
        -- (`$x>0$ for all $x>3$ and every $y\in B$ is negative`: two statements)
        if nps.any phraseStates then (c, r) else
        (nps.foldr (fun np acc => Clause.forEveryNP acc np) c, r3)
      | none => (c, r)
    -- `$x$ is positive for all $x\in A$`, `… for all $R\in\mathcal{G}$ and all $x,y\in V$ with
    -- $R(x,y)$`: binders written as formulas after a clause in words (a formula has its own)
    | .m _ :: _ =>
      match mathBinders 4 r2 [] with
      | some (bs, r3) => if clauseEnd r3 then (bs.foldr (fun b acc => Clause.under b acc) c, r3) else (c, r)
      | none => (c, r)
    | _ => (c, r)
  | none => (c, r)

/-- The binder that the last formula of a clause ends with (`… or $y\le x$ for all
$x,y\in A$`): its letters, their set, and the clause without it. -/
def lastScope : Nat → Clause → Option (List Codes × MT × Clause)
  | 0, _ => none
  | f + 1, c => match c with
    | .scoped m vs (some d) none => if vs.isEmpty then none else some (vs, d, .fact m)
    | .orC a b => (lastScope f b).map fun (vs, d, b') => (vs, d, .orC a b')
    | _ => none

/-- The letters of the ranges among the words `cs`, from the first `for` on: `x` and `y` of `with $xy=1$ for all $x\in G$ and some $y\in H$`. -/
def rangeLetters (cs : List Chunk) : List Codes :=
  let cs := cs.dropWhile fun c => match c with | .w w => w != w!"for" | _ => true
  ((List.range cs.length).flatMap fun i => match (cs[i]? : Option Chunk) with
    | some (.w q) => if q == w!"for" then trailingVars (cs.drop i) else
        if [w!"all", w!"every", w!"each", w!"any", w!"some"].contains q then trailingVars (.w w!"for" :: cs.drop i) else []
    | _ => []).eraseDups

/-- Whether the words behind `the` describe an object by one that they leave open, `boundary of a cell of $K$`, `square of an integer`, `sum of two squares`: there may
be several objects that they fit. The words of a condition do not count, `integer with a square root`. -/
def leavesOpen (cs : List Chunk) : Bool :=
  let own := cs.takeWhile fun c => match c with
    | .w w => ![w!"with", w!"such", w!"satisfying", w!"that", w!"which", w!"whose", w!"where", w!"for"].contains w
    | _ => true
  (List.range own.length).any fun i => match (own[i]? : Option Chunk) with
    | some (.w w) => [w!"a", w!"an", w!"some", w!"any"].contains w ||
        ([w!"two", w!"three", w!"four", w!"several", w!"finitely", w!"infinitely", w!"many"].contains w && i > 0 && match (own[i - 1]? : Option Chunk) with
          | some (.w p) => [w!"of", w!"in", w!"on"].contains p
          | _ => false)
    | _ => false

/-- The phrases that a clause says of objects, each with its object, `$x$` and `the integer with $2x=4$` in `$x$ is the integer with $2x=4$`, also in the
parts of the clause. -/
def Clause.saidPhrases : Nat → Clause → List (MT × List Chunk)
  | 0, _ => []
  | f + 1, c => match c with
    | .isA s np _ => [(s, np)]
    | .both cs => cs.flatMap (Clause.saidPhrases f)
    | .orC a b | .iffC a b | .xorC a b | .ifClause a b | .firstOf a b => Clause.saidPhrases f a ++ Clause.saidPhrases f b
    | .ifThen _ c | .under _ c | .forEveryNP c _ | .noneExist c | .thereIs _ c | .aliased _ c => Clause.saidPhrases f c
    | _ => []

/-- Whether the formula `c` names the letter `v`. -/
def chunkNames (v : Codes) (c : Chunk) : Bool := match c with
  | .m ts | .d ts _ => ts.contains (.id v) || (match v with | 92 :: n => ts.contains (.cmd n) | _ => false)
  | _ => false

/-- Whether the phrase `the NOUN with $φ$` (`such that`, `satisfying`, `whose`) names one of the letters `vs` in its condition. -/
def conditionNames (vs : List Codes) (np : List Chunk) : Bool :=
  let opens (c : Chunk) : Bool := match c with
    | .w w => [w!"with", w!"such", w!"satisfying", w!"satisfies", w!"that", w!"which", w!"whose", w!"where"].contains w
    | _ => false
  (kw [w!"the"] np).isSome && (np.dropWhile (!opens ·)).any fun c => vs.any (chunkNames · c)

/-- `CLAUSE for every|all|each NP`, `rangeAfter`. In `$e$ is the element of $G$ with $ex=x$ for all $x\in G$` the range belongs to the condition that says which
element it is, and not in front of the statement: it becomes a part of the phrase, which `Compile.theNoun` reads. Deeper in a clause it is not read. -/
def everyNPAfter (c : Clause) (r : List Chunk) : Clause × List Chunk :=
  if !(c.saidPhrases 8).any (fun (_, np) => (kw [w!"the"] np).isSome) then rangeAfter c r else
  let res := rangeAfter c r
  let span := r.take (r.length - res.2.length)
  let vs := rangeLetters (.w w!"for" :: span)
  let names (m : MT) : Bool := vs.any fun v => MT.mentions v 64 m
  let own (s : MT) (np : List Chunk) : Bool := conditionNames vs np && !names s
  if span.isEmpty || !(c.saidPhrases 8).any (fun (s, np) => own s np) then res else
  match c with
  | .isA s np neg => (.isA s (np ++ span) neg, res.2)
  | .both cs => match cs.getLast? with
    | some (.isA s np neg) =>
      let others := cs.dropLast.all fun c => match c with
        | .fact m => !names m
        | .isA s np _ => !names s && !np.any fun ch => vs.any (chunkNames · ch)
        | _ => false
      if own s np && others then (.both (cs.dropLast ++ [.isA s (np ++ span) neg]), res.2) else (c, r)
    | _ => (c, r)
  | _ => (c, r)

/-- Whether the range `r` after the equivalence at the start of `cs` is one of its second side alone, since the first side does not name its letter:
`$a>0$ if and only if there is $x\in A$ satisfying $x<y$ for all $y\in B$`. -/
def rangeOfSide (cs r : List Chunk) : Bool :=
  match (List.range (cs.length - r.length)).find? fun i => (kw [w!"if", w!"and", w!"only", w!"if"] (cs.drop i)).isSome with
  | none => false
  | some i =>
    let vs := trailingVars r
    !vs.isEmpty && !(cs.take i).any fun c => match c with
      | .m ts | .d ts _ => vs.any fun v => ts.contains (.id v)
      | _ => false

/-- `NAME[, NAME] and|or NAME`, ending a clause; `or` makes a disjunction. -/
def notionList (cs : List Chunk) : Option (List (List Codes) × Bool × List Chunk) := do
  let (n1, r1) := nameWords 8 cs []
  if n1.isEmpty then none else
  match kw [w!"and"] r1 <|> kw [w!"or"] r1 with
  | some r2 =>
    let disj := (kw [w!"or"] r1).isSome
    let (n2, r3) := nameWords 8 r2 []
    if n2.isEmpty then
      -- `and` before a formula: the next clause
      match r2 with
      -- (not `and $2$-regular`: a formula and a hyphen begin an adjective)
      | .m _ :: .p 45 :: .w _ :: _ => none
      | .m _ :: _ => if disj then none else some ([n1], false, r1)
      | _ => none
    else if !clauseEnd r3 then none else some ([n1, n2], disj, r3)
  | none => if clauseEnd r1 then some ([n1], false, r1) else none

/-! ### Nouns before a formula

`the integer $x$ is positive` says two things of `x`. The clause of the noun is `.isA x (@noun integer)`, and it is joined to the clause of the verb (`.both`). A noun
that says nothing of a formula (`the number $x$`) has no clause. Where the text has said it before, or the type of the formula says it, the compiler
leaves it out (`Compile.nounTm`, `Elab.withoutSaid`). -/

/-- The word before the words of a noun, in the clause that says what the noun says of a formula. -/
def nounMark : Codes := w!"@noun"

/-- Whether the clause is what a noun before a formula says of it. -/
def Clause.isNoun : Clause → Bool
  | .isA _ (.w m :: _) _ => m == nounMark
  | _ => false

/-- The clause without what the nouns before its formulas say. -/
def Clause.bare : Clause → Clause
  | .both cs => match cs.filter (!·.isNoun) with
    | [c] => c
    | _ => .both cs
  | c => c

/-- Nouns that say nothing of a formula (`the number $x$`, `the point $x$`). -/
def plainNouns : List Codes := [w!"number", w!"numbers", w!"value", w!"values", w!"quantity", w!"quantities", w!"expression", w!"expressions", w!"point",
  w!"points", w!"element", w!"elements", w!"object", w!"objects", w!"term", w!"terms"]

/-- Nouns for a value that something has (`the length $x$`): the sentence is about the value. -/
def valueNouns : List Codes := [w!"distance", w!"distances", w!"length", w!"lengths", w!"norm", w!"norms", w!"degree", w!"degrees", w!"size", w!"sizes",
  w!"cardinality", w!"cardinalities", w!"maximum", w!"maxima", w!"minimum", w!"minima", w!"supremum", w!"suprema", w!"infimum", w!"infima"]

/-- The operation that words name (`the sum $a+b$`, `the square roots $\sqrt a$ and $\sqrt b$`), in the singular. -/
def operationNoun (ws : List Codes) : Option Codes :=
  let one (w : Codes) : Codes := if w.getLast? == some 115 then w.dropLast else w
  match ws with
  | [w] =>
    if [w!"sum", w!"product", w!"quotient", w!"ratio", w!"fraction", w!"difference", w!"power", w!"composition", w!"composite", w!"union",
      w!"intersection", w!"integral", w!"limit", w!"factorial", w!"derivative"].contains (one w) then some (one w) else none
  | [a, w] =>
    if (a == w!"binomial" && one w == w!"coefficient") || (a == w!"absolute" && one w == w!"value") || (a == w!"square" && one w == w!"root") then some a
    else none
  | _ => none

/-- Whether a formula may stand after the name of an operation: it is written with this operation, or shows none (`the sum $S_n$`), not `the sum $ab$`. -/
def fitsOperation (n : Codes) (m : MT) : Bool :=
  let has : List Codes := match m with
    | .add _ _ | .bigop true _ _ _ _ => [w!"sum"]
    | .minus _ _ => [w!"sum", w!"difference"]
    | .mul _ _ | .bigop false _ _ _ _ => [w!"product"]
    | .div _ _ | .frac _ _ => [w!"quotient", w!"ratio", w!"fraction"]
    | .abs _ => [w!"absolute"]
    | .int _ _ _ _ => [w!"integral"]
    | .limit _ _ _ => [w!"limit"]
    | .app (.id s) _ =>
      if s == w!"\\cup" || s == w!"@bigcup" then [w!"union"]
      else if s == w!"\\cap" || s == w!"@bigcap" then [w!"intersection"]
      else if s == w!"\\circ" then [w!"composition", w!"composite"]
      else if s == w!"\\setminus" then [w!"difference"]
      else [n]
    | _ => [n]
  has.contains n

/-- The names of the operator that a formula is written with: `the variance $\operatorname{Var}(X)$` says nothing that the formula does not. -/
def operatorNames (m : MT) : List (List Codes) :=
  let table : List (Codes × List Codes) := [(w!"gcd", [w!"greatest", w!"common", w!"divisor"]), (w!"lcm", [w!"least", w!"common", w!"multiple"]),
    (w!"E", [w!"expectation"]), (w!"E", [w!"expected", w!"value"]), (w!"E", [w!"mean"]), (w!"P", [w!"probability"]), (w!"Pr", [w!"probability"]),
    (w!"Var", [w!"variance"]), (w!"var", [w!"variance"]), (w!"Cov", [w!"covariance"]), (w!"cov", [w!"covariance"]),
    (w!"det", [w!"determinant"]), (w!"tr", [w!"trace"]), (w!"Tr", [w!"trace"]), (w!"rank", [w!"rank"]), (w!"rk", [w!"rank"]),
    (w!"dim", [w!"dimension"]), (w!"ker", [w!"kernel"]), (w!"im", [w!"image"]), (w!"span", [w!"span"]),
    (w!"Re", [w!"real", w!"part"]), (w!"Im", [w!"imaginary", w!"part"]), (w!"exp", [w!"exponential"]), (w!"log", [w!"logarithm"]),
    (w!"ln", [w!"logarithm"]), (w!"log", [w!"natural", w!"logarithm"]), (w!"ln", [w!"natural", w!"logarithm"]), (w!"sin", [w!"sine"]),
    (w!"cos", [w!"cosine"]), (w!"tan", [w!"tangent"])]
  let letters (n : Codes) : Codes :=
    if [w!"@expect", w!"@rexp", w!"@sexp"].contains n then w!"E" else if [w!"@prob", w!"@sprob"].contains n then w!"P" else
    let inside := (n.dropWhile (· != 123)).drop 1
    if inside.isEmpty then n.dropWhile (· == 92) else inside.takeWhile (· != 125)
  let named (n : Codes) : List (List Codes) := (table.filter (·.1 == letters n)).map (·.2)
  match m with
  | .app (.id n) _ | .mul (.id n) _ | .app (.sub (.id n) _) _ | .mul (.sub (.id n) _) _ => named n
  | .abs _ => [[w!"absolute", w!"value"], [w!"modulus"], [w!"order"], [w!"size"]]
  | .sup x e =>
    let base : List (List Codes) := match x with | .id n => if n == w!"e" then [[w!"exponential"]] else [] | _ => []
    base ++ match e with
      | .neg (.num 1) => [[w!"inverse"]]
      | .id n => if n == w!"\\top" then [[w!"transpose"]] else []
      | _ => []
  | _ => []

/-- Whether a formula is written with an operation, and is no name: `a-b`, `\frac1n\sum_{i=1}^na_i`, not `e`, `e_n` or `e(x)`. -/
def isWrittenOut : MT → Bool
  | .add _ _ | .minus _ _ | .mul _ _ | .div _ _ | .frac _ _ | .sup _ _ | .bigop .. | .int .. | .abs _ | .neg _ => true
  | _ => false

/-- Whether a formula is written as a polynomial: sums and products of letters and numbers, and powers with a natural number as exponent. -/
def isPolynomialForm : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m => match m with
    | .id _ | .num _ | .sub _ _ => true
    | .add x y | .minus x y | .mul x y => isPolynomialForm f x && isPolynomialForm f y
    | .neg x | .sup x (.num _) => isPolynomialForm f x
    | _ => false

/-- Whether the words after a formula say something of its value: a comparison or a sign (`is at least $1$`, `equals $y$`, `is positive`). That it has a root or a
degree, is irreducible or even, lies in `$R[x]$` or divides another one is said of a polynomial itself. -/
def saysOfValue (r : List Chunk) : Bool :=
  let r1 := match r with
    | .w v :: r' => if v == w!"is" then r'.dropWhile fun (c : Chunk) => match c with
        | .w w => [w!"not", w!"non", w!"always", w!"never", w!"strictly"].contains w
        | .p 45 => true
        | _ => false else []
    | _ => []
  (match r1 with
    | .w a :: _ => [w!"at", w!"less", w!"smaller", w!"greater", w!"larger", w!"equal", w!"positive", w!"negative", w!"nonnegative", w!"nonpositive"].contains a
    | _ => false) ||
  [[w!"equals"], [w!"exceeds"], [w!"does", w!"not", w!"equal"], [w!"does", w!"not", w!"exceed"]].any fun p => (kw p r).isSome

/-- Whether the words are a role that the formula shows: `the denominator $x^2+1$`, `the left-hand side $a^2+b^2$`, `the error $a-b$`. And `the polynomial
$x^2+x+1$` where the sentence is about its value (`value`, `saysOfValue`), not in `the polynomial $x^2+a$ has no real root`. -/
def isShownRole (ws : List Codes) (m : MT) (value : Bool) : Bool :=
  isWrittenOut m && ([[w!"numerator"], [w!"denominator"], [w!"exponent"], [w!"error"], [w!"left", w!"side"], [w!"right", w!"side"],
    [w!"left", w!"-", w!"hand", w!"side"], [w!"right", w!"-", w!"hand", w!"side"]].contains ws || (value && ws == [w!"polynomial"] && isPolynomialForm 32 m))

/-- Whether the words are the mean of a list that the formula writes out: `the arithmetic mean $\frac1n\sum_{i=1}^na_i$`, `the geometric mean
$\sqrt[n]{a_1\cdots a_n}$`. -/
def isListMean (ws : List Codes) (m : MT) : Bool :=
  let big (isSum : Bool) (m : MT) : Bool := match m with
    | .bigop s _ _ _ _ | .app (.id _) [.bigop s _ _ _ _] => s == isSum
    | _ => false
  match m with
  | .mul x y | .frac x y | .div x y => (big true x || big true y) &&
      [[w!"arithmetic", w!"mean"], [w!"sample", w!"mean"], [w!"empirical", w!"mean"], [w!"mean"], [w!"average"]].contains ws
  | .sup x _ => big false x && ws == [w!"geometric", w!"mean"]
  | _ => false

/-- What the words `ws` before the formula `m` say of it, as a clause; none for a noun that says nothing. `value`: the sentence is about the value of the formula. -/
def nounClause (ws : List Chunk) (m : MT) (value : Bool) : List Clause :=
  let idle := [w!"given", w!"arbitrary", w!"chosen", w!"fixed", w!"resulting", w!"corresponding", w!"above"]
  let words := ws.map fun (c : Chunk) => match c with | .w w => lower w | _ => w!"-"
  -- (`the fixed point $x$`: a term of its own)
  let ws' := if (words.zip (words.drop 1)).any fun (a, b) => a == w!"fixed" && (b == w!"point" || b == w!"points") then ws else
    ws.dropWhile fun (c : Chunk) => match c with | .w w => idle.contains (lower w) | _ => false
  let x := match m with | .chain x (_ :: _) => x | m => m
  let keys := ws'.map fun (c : Chunk) => match c with | .w w => lower w | _ => w!"-"
  let plain : Bool := match keys with
    | [] => true
    | [w] => plainNouns.contains w || valueNouns.contains w
    | _ => false
  let shown : Bool := (operatorNames x).contains keys || isListMean keys x || isShownRole keys x value
  if plain || shown || (operationNoun keys).any (fitsOperation · x) then [] else
  [.isA x (.w nounMark :: ws') false]

/-- The clause `c` with those of the nouns in it. -/
def withNouns (ns : List Clause) (c : Clause) : Clause := if ns.isEmpty then c else .both (ns ++ [c])

/-- `[the WORDS] $X$`, possibly `$X\coloneqq e$`: a term named by a phrase, with what the words say of it (`nounClause`: whether the sentence is about the value is
not known here). -/
def namedTerm (cs : List Chunk) (obj : Bool := false) : Option ((Bool → List Clause) × MT × List Chunk) := do
  match kw [w!"the"] cs with
    | some r' =>
      -- (`the $n$th coefficient of $f$`: an ordinal number first, a notion of the vocabulary)
      if (match r' with
          | .m _ :: .w o :: _ => o == w!"th" || o == w!"st" || o == w!"nd" || o == w!"rd"
          | _ => false) then
        if let some (m, r) := notionSubj cs <|> notionSubj cs true then return (fun _ => [], m, r)
      let ws := r'.takeWhile (fun c => match c with | .w _ | .p 45 => true | _ => false)
      -- (the words name the term: `the arithmetic mean $\frac{a+b}{2}$`; after a
      -- preposition the formula is not what they name: `the probability of an exit at $-1$`)
      let preps := [w!"of", w!"at", w!"in", w!"on", w!"to", w!"for", w!"by", w!"with", w!"from",
        w!"over", w!"under", w!"between", w!"into", w!"through", w!"about", w!"near", w!"after",
        w!"before", w!"than", w!"as", w!"per", w!"via", w!"along", w!"across", w!"among", w!"within"]
      -- (`modulo` before the object of a comparison, `$z$ equals the standard character modulo $n$
      -- at $j$`: a notion; a subject with these words is a value that it names)
      let preps := if obj then preps ++ [w!"modulo"] else preps
      -- (or a notion of the vocabulary with its arguments: `the distance between $P$ and $Q$`)
      if ws.any (fun c => match c with | .w w => preps.contains (lower w) | _ => false) then
        let (m, r) ← (if obj then notionSubj cs true <|> notionSubj cs else notionSubj cs <|> notionSubj cs true)
        return (fun _ => [], m, r)
      let (m, r) ← formula (r'.drop ws.length)
      some (nounClause ws m, m, r)
    | none =>
      let (m, r) ← formula cs
      some (fun _ => [], m, r)

/-- `is at most`, `is at least`, `is less than`, `is greater than`, `is equal to`,
`does not exceed`, `equals`. -/
def compareRel (cs : List Chunk) : Option (Rel × List Chunk) :=
  ((kw [w!"is", w!"at", w!"most"] cs).map (.le, ·)) <|> ((kw [w!"does", w!"not", w!"exceed"] cs).map (.le, ·)) <|>
  ((kw [w!"is", w!"at", w!"least"] cs).map (.ge, ·)) <|> ((kw [w!"is", w!"less", w!"than"] cs).map (.lt, ·)) <|>
  ((kw [w!"is", w!"smaller", w!"than"] cs).map (.lt, ·)) <|> ((kw [w!"is", w!"greater", w!"than"] cs).map (.gt, ·)) <|>
  ((kw [w!"is", w!"larger", w!"than"] cs).map (.gt, ·)) <|> ((kw [w!"is", w!"equal", w!"to"] cs).map (.eq, ·)) <|>
  ((kw [w!"equals"] cs).map (.eq, ·)) <|>
  -- (`the identity of $G$ lies in $H$`, `the order of $H$ divides the order of $G$`)
  ((kw [w!"lies", w!"in"] cs).map (.mem, ·)) <|> ((kw [w!"belongs", w!"to"] cs).map (.mem, ·)) <|>
  ((kw [w!"does", w!"not", w!"lie", w!"in"] cs).map (.nmem, ·)) <|> ((kw [w!"does", w!"not", w!"belong", w!"to"] cs).map (.nmem, ·)) <|>
  ((kw [w!"divides"] cs).map (.dvd, ·)) <|> ((kw [w!"does", w!"not", w!"divide"] cs).map (.ndvd, ·)) <|>
  ((kw [w!"exceeds"] cs).map (.gt, ·)) <|>
  -- (`the degree of $pq$ is the degree of $p$ plus the degree of $q$`: equal to a sum of
  -- notions, as `equals`)
  (do
    let r ← kw [w!"is"] cs
    let _ ← kw [w!"the"] r
    let upTo := r.takeWhile fun c => match c with | .p _ => false | _ => true
    let ops := [w!"plus", w!"minus", w!"times"]
    if !((List.range upTo.length).any fun i => match (upTo[i]? : Option Chunk), (upTo[i + 1]? : Option Chunk) with
        | some (.w o), some (.w t) => ops.contains o && t == w!"the"
        | some (.w o), some (.m _) => ops.contains o && i + 2 == upTo.length
        | _, _ => false) then none
    some (.eq, r))

/-- `$A\to L$ as $v\to c$`, `$A\sim B$ as $v\to c$`, `$A=o(B)$ as $v\to c$`: the limit of `A`
is `L`, of `A/B` is `1`, of `A/B` is `0` (a finite limit). `$A=O(B)$ as $v\to c$`: `|A|\le
C|B|` near `c` for some `C` (the marker `@bigO`). -/
def asLimit (cs : List Chunk) : Option (Clause × List Chunk) := do
  let (ts, r) ← mathChunk cs
  let r1 ← kw [w!"as"] r
  let (ts2, r2) ← mathChunk r1
  let m ← asLimitMT ts ts2
  some (.fact m, r2)

/-- `$a_n\to L$` without `as …`: the limit as the index of the term tends to `∞`. -/
def bareLimit (cs : List Chunk) : Option (Clause × List Chunk) := do
  let (ts, r) ← mathChunk cs
  if (kw [w!"as"] r).isSome then none
  let m ← seqLimitMT ts
  some (.fact m, r)

/-- `the statement|claim|assertion|result|lemma|… holds|is true for $E$` (`for some $n$`,
`for a given $n$`), `… for all|every|each $m<n$`, and `… for all smaller values`: the
statement of the result that is being proved, about `E`, about every `m` of the binder,
or about every value of the variable of the induction below it. -/
def stmtClause (cs : List Chunk) : Option (Clause × List Chunk) := do
  let r ← kw [w!"the"] cs
  let r ← [w!"statement", w!"claim", w!"assertion", w!"result", w!"lemma", w!"theorem", w!"proposition",
    w!"corollary", w!"formula", w!"identity", w!"inequality", w!"bound"].findSome? fun n => kw [n] r
  let r ← kw [w!"holds"] r <|> kw [w!"is", w!"true"] r <|> kw [w!"is", w!"valid"] r
  let r ← kw [w!"for"] r
  match kw [w!"all"] r <|> kw [w!"every"] r <|> kw [w!"each"] r with
  | some r1 =>
    -- `for all smaller values [of $n$]`, `for all [positive] integers less than $n$`
    let kinds : List Codes := [w!"value", w!"values", w!"integer", w!"integers", w!"number", w!"numbers",
      w!"index", w!"indices", w!"case", w!"cases"]
    let signs : List Codes := [w!"positive", w!"nonnegative", w!"non-negative", w!"natural"]
    let var (r : List Chunk) : Option (Codes × List Chunk) := match r with
      | .m [.id v] :: r' => some (v, r')
      | _ => none
    let below : Option (Clause × List Chunk) :=
      (do
        let r2 ← kw [w!"smaller"] r1
        let r2 := (signs.findSome? fun w => kw [w] r2).getD r2
        let r3 ← kinds.findSome? fun w => kw [w] r2
        match kw [w!"of"] r3 >>= var with
        | some (v, r4) => some (.stmtBelow (some v), r4)
        | none => some (.stmtBelow none, r3)) <|>
      (do
        let r2 := (signs.findSome? fun w => kw [w] r1).getD r1
        let r3 ← kinds.findSome? fun w => kw [w] r2
        let r4 ← kw [w!"less", w!"than"] r3 <|> kw [w!"smaller", w!"than"] r3 <|> kw [w!"below"] r3
        let (v, r5) ← var r4
        some (.stmtBelow (some v), r5))
    match below with
    | some res => some res
    | none =>
    let (ts, r2) ← mathChunk r1
    match binderMath ts with
    | some ([v], d) => some (.under (.every [v] d) (.stmtAt (.id v)), r2)
    | _ => none
  | none =>
    let r := (kw [w!"some"] r <|> kw [w!"a", w!"given"] r <|> kw [w!"a", w!"fixed"] r).getD r
    let (e, r2) ← formula r
    some (.stmtAt e, r2)

/-- A set as the object of an operator's phrase: a formula, or `the subspace of the component
$F_S$` (the functions whose component for `S` is all of them). -/
def opObject (cs : List Chunk) : Option (MT × List Chunk) :=
  (do
    let r ← kw [w!"the", w!"subspace", w!"of", w!"the", w!"component"] cs <|> kw [w!"the", w!"subspace", w!"of"] cs
    let (m, r1) ← formula r
    some (.app (.id w!"@hsub") [m], r1)) <|>
  formula cs

/-- The phrases of an operator (the field `hilbert`), joined by `and`: `fixes the constants`,
`maps $A$ into itself|$B$ [with norm $r$] [, with norm at most $c$ on it]`, `is $c$ times
the identity on $A$`. The subject is a formula, or `the operator $T$`. -/
def opClauses (cs : List Chunk) : Option (List Clause × List Chunk) := do
  let cs := (kw [w!"the", w!"operator"] cs).getD cs
  let (op, r) ← formula cs
  let one (r : List Chunk) : Option (Clause × List Chunk) :=
    (do
      let r1 ← kw [w!"fixes", w!"the", w!"constants"] r
      some (.fixesConsts op, r1)) <|>
    (do
      let r1 ← kw [w!"maps"] r
      let (dom, r2) ← opObject r1
      let r3 ← kw [w!"into"] r2
      let (cod, r4) ← (do let r' ← kw [w!"itself"] r3; some (dom, r')) <|> opObject r3
      -- `with norm $r$`, `, with norm at most $c$ on it`
      let r5 := (punct 44 r4 >>= fun r' => if (kw [w!"with", w!"norm"] r').isSome then some r' else none).getD r4
      match kw [w!"with", w!"norm", w!"at", w!"most"] r5 with
      | some r6 => do
        let (c, r7) ← formula r6
        let r8 := (kw [w!"on", w!"it"] r7).getD r7
        some (.mapsInto op dom cod (some (true, c)), r8)
      | none =>
        match kw [w!"with", w!"norm"] r5 with
        | some r6 => do
          let (c, r7) ← formula r6
          let r8 := (kw [w!"on", w!"it"] r7).getD r7
          some (.mapsInto op dom cod (some (false, c)), r8)
        | none => some (.mapsInto op dom cod none, r4)) <|>
    (do
      let r1 ← kw [w!"is"] r
      let (c, r2) ← formula r1
      let r3 ← kw [w!"times", w!"the", w!"identity", w!"on"] r2
      let (dom, r4) ← opObject r3
      some (.timesId op c dom, r4))
  let (c1, r1) ← one r
  let rec more : Nat → List Clause → List Chunk → List Clause × List Chunk
    | 0, acc, r => (acc.reverse, r)
    | f + 1, acc, r =>
      match kw [w!"and"] r >>= one with
      | some (c, r') => more f (c :: acc) r'
      | none => (acc.reverse, r)
  some (more 4 [c1] r1)

/-- Formulas separated by `,`, `, and` and `and`: `$X$, $Y$, and $Z$`. -/
def formulaList : Nat → List Chunk → List MT → Option (List MT × List Chunk)
  | 0, _, _ => none
  | f + 1, cs, acc => do
    let (m, r) ← formula cs
    let acc := m :: acc
    match (punct 44 r >>= fun r' => (kw [w!"and"] r').getD r' |> some) <|> kw [w!"and"] r with
    | some r' => match r' with
      | .m _ :: _ => formulaList f r' acc
      | _ => some (acc.reverse, r)
    | none => some (acc.reverse, r)

/-- `the components $G_\emptyset$, $G_{\{1\}}$, and $G_{\{2\}}$ vanish`: each is zero. `Its
components are $F_\emptyset=0$, …, and $F_{\{1,2\}}=…$, with $φ$ and hence $ψ$`: the formulas,
and those after `with`. -/
def componentsClause (cs : List Chunk) : Option (Clause × List Chunk) :=
  (do
    let r := (kw [w!"the", w!"components"] cs <|> kw [w!"the", w!"functions"] cs).getD cs
    let (ms, r1) ← formulaList (r.length + 1) r []
    let r2 ← kw [w!"vanish"] r1 <|> kw [w!"vanishes"] r1
    some (.both (ms.map fun m => Clause.fact (.chain m [(.eq, .num 0)])), r2)) <|>
  (do
    let r ← kw [w!"its", w!"components", w!"are"] cs <|>
      (do let r0 ← kw [w!"the", w!"components", w!"of"] cs; let (_, r1) ← formula r0; kw [w!"are"] r1)
    let (ms, r1) ← formulaList (r.length + 1) r []
    -- `, with $φ$ [and hence $ψ$]`
    let (more, r2) := match punct 44 r1 >>= kw [w!"with"] with
      | some r' => match formula r' with
        | some (m1, r'') => match kw [w!"and", w!"hence"] r'' >>= formula with
          | some (m2, r3) => ([m1, m2], r3)
          | none => ([m1], r'')
        | none => ([], r1)
      | none => ([], r1)
    some (.both ((ms ++ more).map Clause.fact), r2))

/-- `$a$ at $X$ and $b$ at $Y$`: values and points. -/
def atPairs : Nat → List Chunk → List (MT × MT) → Option (List (MT × MT) × List Chunk)
  | 0, _, _ => none
  | f + 1, cs, acc => do
    let (a, r1) ← formula cs
    let r2 ← kw [w!"at"] r1
    let (x, r3) ← formula r2
    let acc := (a, x) :: acc
    match kw [w!"and"] r3 with
    | some r4 =>
      match formula r4 with
      | some (_, r5) => if (kw [w!"at"] r5).isSome then atPairs f r4 acc else some (acc.reverse, r3)
      | none => some (acc.reverse, r3)
    | none => some (acc.reverse, r3)

/-- `and WORD …`, `, WORD …`: more words of a list follow. -/
def moreWords (r : List Chunk) : Bool :=
  match r with
  -- (`bounded below`, `bounded at infinity`: an adjective of the vocabulary that begins
  -- with a standard one)
  -- (`Lipschitz with respect to $d$`)
  | .w w :: .w w2 :: _ =>
    w == w!"and" || w == w!"at" || w == w!"below" || w == w!"above" || (w == w!"with" && w2 == w!"respect") ||
      -- (`Lipschitz in the second variable`)
      (w == w!"in" && w2 == w!"the") || !notionStops.contains w
  | .w w :: .m _ :: .p 45 :: .w _ :: _ => w == w!"and"
  -- (`open in $\tau$`, `continuous from $\tau$ to $\sigma$`: with a topology of the vocabulary)
  | .w w :: .m _ :: _ => w == w!"in" || w == w!"from"
  | .p 44 :: .w _ :: _ => true
  -- (`continuous multilinear`: a further word that ends no clause, an adjective of the
  -- vocabulary that begins with a standard one)
  | .w w :: _ => w == w!"below" || w == w!"above" || !notionStops.contains w
  | _ => false

/-- `v` is the index of a subscript in the formula (`a_n` for `n`). -/
def mtIndexedBy (v : Codes) : Nat → MT → Bool
  | 0, _ => false
  | k + 1, m => match m with
    | .sub b i => (match i with | .id w => w == v | _ => mtIndexedBy v k i) || mtIndexedBy v k b
    | .sup b e => mtIndexedBy v k b || mtIndexedBy v k e
    | .app g xs => mtIndexedBy v k g || xs.attach.any (fun ⟨x, _⟩ => mtIndexedBy v k x)
    | .add x y | .minus x y | .mul x y | .div x y | .frac x y => mtIndexedBy v k x || mtIndexedBy v k y
    | .neg x | .abs x => mtIndexedBy v k x
    | .chain x rs => mtIndexedBy v k x || rs.attach.any (fun ⟨(_, y), _⟩ => mtIndexedBy v k y)
    | _ => false

/-- One clause, without its citations. Must be followed by a clause boundary. -/
def clause1 (cs : List Chunk) (strictAdj : Bool := false) : Option (Clause × List Chunk) :=
  match stmtClause cs with
  | some res => some res
  | none =>
  match componentsClause cs with
  | some res => some res
  | none =>
  -- `the product of … has the expectation $φ$`: the formula (the words name its subject)
  match (do
      let r ← wordsThen [w!"has", w!"the", w!"expectation"] cs
      let (m, r') ← formula r
      match m with
      | .chain _ _ => some (Clause.fact m, r')
      | _ => none) with
  | some res => some res
  | none =>
  -- `the copula $C_{r,g}$ of~\eqref{eq:Crg} has $φ$`: the formula (the words, formulas that
  -- state nothing and references name its subject)
  match (do
      let i := (cs.findIdx? fun (c : Chunk) => match c with | .w v => v == w!"has" | _ => false).getD 0
      let cs' := (cs.take i).filter (fun (c : Chunk) => match c with | .r _ _ => false | _ => true) ++ cs.drop i
      let r ← wordsThen [w!"has"] cs'
      let (m, r') ← formula r
      match m with
      | .chain _ _ => some (Clause.fact m, r')
      | _ => none) with
  | some res => some res
  | none =>
  -- `the four affine coefficients $\beta$, …, and $\rho_{\mathrm N}$ equal $r$ at $M_r$ and
  -- $-r$ at $W_r$`: each function has these values at these points
  match (do
      let ws := cs.takeWhile fun (c : Chunk) => match c with | .w _ => true | _ => false
      let (fs, r1) ← formulaList 8 (cs.drop ws.length) []
      let r2 ← kw [w!"equal"] r1 <|> kw [w!"equals"] r1
      let (pairs, r3) ← atPairs 4 r2 []
      some (Clause.both (fs.flatMap fun fn => pairs.map fun (a, x) =>
        Clause.fact (.chain (.app fn [x]) [(.eq, a)])), r3)) with
  | some res => some res
  | none =>
  -- `$Q_{r^2}$ from Lemma~\ref{l} has $R=r$ and $D=0$`
  match (do
      let (sm, r) ← formula cs
      match sm with
      | .chain _ _ => none
      | _ =>
      let (fromL, r1) := match kw [w!"from"] r >>= cite with
        | some (l, r') => (some l, r')
        | none => (none, r)
      let r2 ← kw [w!"has"] r1
      let (m1, r3) ← formula r2
      let (ms, r4) := match kw [w!"and"] r3 >>= formula with
        | some (m2, r') => ([m1, m2], r')
        | none => ([m1], r3)
      if !ms.all (fun m => match m with | .chain _ _ => true | _ => false) then none else
      some (Clause.hasProps sm fromL ms, r4)) with
  | some res => some res
  | none =>
  -- `$T$ is a function of the first $n$ observations`
  match (do
      let (fm, r) ← formula cs
      let r1 ← kw [w!"is", w!"a", w!"function", w!"of", w!"the", w!"first"] r
      let (m, r2) ← formula r1
      let r3 ← kw [w!"observations"] r2
      some (Clause.firstObs fm m, r3)) with
  | some res => some res
  | none =>
  -- `$F$ depends only on the first $m$ terms`
  match (do
      let (fm, r) ← formula cs
      let r1 ← kw [w!"depends", w!"only", w!"on", w!"the", w!"first"] r
      let (m, r2) ← formula r1
      let r3 ← kw [w!"terms"] r2
      some (Clause.dependsFirst fm m, r3)) with
  | some res => some res
  | none =>
  -- the phrases of an operator: one clause, or `both`
  match opClauses cs with
  | some ([c], r) => some (c, r)
  | some (cs', r) => some (.both cs', r)
  | none =>
  match asLimit cs <|> bareLimit cs with
  | some res => some res
  | none =>
  -- It holds that DISPLAY
  match kw [w!"it", w!"holds", w!"that"] cs with
  | some r => do let (m, _, r') ← display r; some (.holds m, r')
  | none =>
  -- $φ$ if and only if $ψ$
  match (do
      -- (`$x<y$ if and only if $x\le y$ and $x\ne y$`: `and` and `or` without a comma join
      -- statements inside the second side of the equivalence)
      let (p, r) ← formula cs
      let r1 ← kw [w!"if", w!"and", w!"only", w!"if"] r
      let (q, r2) ← formulaJoin r1
      let iffAhead (r : List Chunk) : Bool :=
        let upTo := r.takeWhile fun (c : Chunk) => match c with | .p 44 | .p 46 | .p 59 => false | _ => true
        (List.range upTo.length).any fun i => (kw [w!"if", w!"and", w!"only", w!"if"] (upTo.drop i)).isSome
      -- (`$φ$ iff $ψ$ and $χ$ iff $ω$`: two equivalences)
      let (q, r2) ← if iffAhead r2 then formula r1 else some (q, r2)
      -- (`$a>0$ if and only if $b>0$, $c>0$, and $d>0$`: a list of statements, with commas and
      -- `and` before the last, is the second side)
      let isStmt (m : MT) : Bool := match m with
        | .chain _ (_ :: _) | .lor _ _ | .land _ _ | .lnot _ | .quant _ _ _ _ => true
        | _ => false
      let lastItem (acc : MT) (r3 : List Chunk) : Option (MT × List Chunk) := do
        let (m2, r4) ← formula r3
        if isStmt m2 then some (.land acc m2, r4) else none
      let rec items : Nat → MT → List Chunk → Option (MT × List Chunk)
        | 0, _, _ => none
        | g + 1, acc, r => do
          let (m, r') ← formula r
          if !isStmt m then none
          let acc := MT.land acc m
          match punct 44 r' with
          | some r'' => match kw [w!"and"] r'' with
            | some r3 => lastItem acc r3
            | none => items g acc r''
          | none => (kw [w!"and"] r') >>= lastItem acc
      let (q, r2) := if iffAhead r2 || !isStmt q then (q, r2) else
        ((punct 44 r2 >>= items 8 q).getD (q, r2))
      -- (a clause in words after `and` or `or`, `… and $y$ is positive`: read with the clauses
      -- of the second side, by `clause0`)
      if !iffAhead r2 && ((kw [w!"and"] r2).isSome || (kw [w!"or"] r2).isSome) then none
      -- (`$a\ge0$ if and only if $a+y\ge y$ for every real number $y$`: an object that the
      -- words after the second formula bind is bound in it alone, unless the first names it)
      let named (v : Codes) : Bool := (cs.take (cs.length - r.length)).any fun c => match c with
        | .m ts | .d ts _ => ts.contains (.id v)
        | _ => false
      let vs := trailingVars r2
      if vs.isEmpty || vs.any named then some (Clause.iff p q, r2)
      else
        -- (`… if and only if $f(0)=2$ and $f(i)=1$ for every integer $i$ with …`: the words bind
        -- the last formulas of the second side that name their object, not one before them
        -- that does not)
        let rec landList : Nat → MT → List MT
          | 0, m => [m]
          | g + 1, .land a b => landList g a ++ [b]
          | _, m => [m]
        let rec splitAnd : List Chunk → List Chunk → List (List Chunk)
          | [], acc => [acc.reverse]
          | c :: cs', acc => match c with
            | .w w => if w == w!"and" then acc.reverse :: splitAnd cs' [] else splitAnd cs' (c :: acc)
            | _ => splitAnd cs' (c :: acc)
        let qs := landList 8 q
        let spans := splitAnd (r1.take (r1.length - r2.length)) []
        let namesV (cs' : List Chunk) : Bool := cs'.any fun c => match c with
          | .m ts | .d ts _ => vs.any fun v => ts.contains (.id v)
          | _ => false
        let k := spans.length - (spans.reverse.takeWhile namesV).length
        let joinL (ms : List MT) : MT := match ms with
          | m :: more => more.foldl MT.land m
          | [] => q
        if qs.length == spans.length && 0 < k && k < qs.length then
          let (q', r3) := everyNPAfter (.fact (joinL (qs.drop k))) r2
          some (Clause.iffC (.fact p) (.both [.fact (joinL (qs.take k)), q']), r3)
        else
        let (q', r3) := everyNPAfter (.fact q) r2
        some (Clause.iffC (.fact p) q', r3)) with
  | some res => some res
  | none =>
  -- equality holds exactly on $S$ | when $φ$; it holds exactly on $S$
  -- [both|the|this|these|all] constants|bounds|inequalities are sharp
  match (do
      let r0 := ((kw [w!"both"] cs <|> kw [w!"the"] cs <|> kw [w!"this"] cs <|> kw [w!"these"] cs <|>
        kw [w!"all"] cs).getD cs)
      let r1 ← [w!"constants", w!"constant", w!"bounds", w!"bound", w!"inequalities", w!"inequality",
        w!"estimates", w!"estimate"].findSome? (fun w => kw [w] r0)
      let r2 ← kw [w!"are", w!"sharp"] r1 <|> kw [w!"is", w!"sharp"] r1
      let count : Nat := if (kw [w!"both"] cs).isSome then 2 else
        if [w!"constant", w!"bound", w!"inequality", w!"estimate"].any fun w => (kw [w] r0).isSome then 1 else 0
      some (Clause.sharp count, r2)) with
  | some res => some res
  | none =>
  -- [the function|map|set] $X$ is ADJ, ADJ and ADJ
  match (do
      let fn := (kw [w!"the", w!"function"] cs <|> kw [w!"the", w!"map"] cs).isSome
      let interval := (kw [w!"the", w!"interval"] cs).isSome
      let cs := match kw [w!"the", w!"function"] cs <|> kw [w!"the", w!"map"] cs <|> kw [w!"the", w!"set"] cs <|>
          kw [w!"the", w!"interval"] cs <|>
          kw [w!"the", w!"number"] cs <|> kw [w!"the", w!"class"] cs with
        | some r => r | none => cs
      let (m, r) ← formula cs
      -- (`the interval $A$` says that `A` is one, `nounSubject`)
      if interval && !(match m with | .interval _ _ | .ival _ _ _ _ => true | _ => false) then none
      -- (`the function $f(x)=e^x$`: the map `x\mapsto e^x`)
      let m := match fn, m with
        | true, .chain (.app (.id _) [.id x]) [(.eq, e)] => MT.mapsto (.id x) e
        | _, _ => m
      let r1 ← kw [w!"is"] r
      let (adjs, r2) ← adjectiveList 16 r1 []
      -- (`strictAdj`: not when a further adjective follows that is not a standard one,
      -- `compact and perfect`: the vocabulary's adjectives are read below)
      if strictAdj && moreWords r2 then none
      -- (`continuous at $0$`: a phrase of the vocabulary with an object, below)
      if (match r2 with | .w w :: .m _ :: _ => [w!"at", w!"to", w!"from", w!"near"].contains w | _ => false) then none
      some (Clause.adjectives m adjs, r2)) with
  | some res => some res
  | none =>
  -- $X$ is NAME [and|or NAME]: notions of the article
  match (do
      let (m, r) ← formula cs
      let r1 ← kw [w!"is"] r
      let (names, disj, r2) ← notionList r1
      some (Clause.notions m names disj, r2)) with
  | some res => some res
  | none =>
  match (do
      let r ← kw [w!"equality", w!"holds", w!"exactly"] cs <|> kw [w!"it", w!"holds", w!"exactly"] cs
      -- (`Equality holds if and only if $x=0$ or $x=1$.`: the condition does not end before `or`)
      let whole (r : List Chunk) : Option Unit := match r with
        | .w a :: _ => if a == w!"or" || a == w!"and" then none else some ()
        | _ => some ()
      match kw [w!"on"] r with
      | some r1 => do let (m, r2) ← formula r1; whole r2; some (Clause.equalityOn m, r2)
      | none => do
        let r1 ← kw [w!"when"] r
        let (m, r2) ← formula r1
        let rec cases : Nat → MT → List Chunk → MT × List Chunk
          | 0, m, r => (m, r)
          | f + 1, m, r => match kw [w!"or"] r >>= formula with
            | some (m', r') => cases f (.lor m m') r'
            | none => (m, r)
        let (m, r2) := cases 6 m r2
        whole r2
        some (Clause.equalityWhen m, r2)) with
  | some res => some res
  | none =>
  -- `$a$ and $b$ are nonincreasing on $(0,1)$`
  match (do
      let rec names : Nat → List Chunk → List MT → Option (List MT × List Chunk)
        | 0, _, _ => none
        | f + 1, cs, acc => do
          let (m, r) ← formula cs
          -- a name, or an application with the placeholder `\cdot` (`$h_t(u,\cdot)$`)
          let ok := match m with
            | .id _ => true
            | .app _ args => args.any fun a => match a with | .id n => n == w!"\\cdot" | _ => false
            | _ => false
          if !ok then none else
            match kw [w!"and"] r with
            | some r' => names f r' (m :: acc)
            | none => some ((m :: acc).reverse, r)
      let cs := (kw [w!"the", w!"functions"] cs <|> kw [w!"the", w!"function"] cs).getD cs
      let (fs, r1) ← names (cs.length + 1) cs []
      let r2 ← kw [w!"are"] r1 <|> kw [w!"is"] r1
      let (mono, r3) ← monoWord r2
      let r4 ← kw [w!"on"] r3
      let (d, r5) ← formula r4
      some (Clause.monoFns fs d mono, r5)) with
  | some res => some res
  | none =>
  -- [both] [the] [parameter] maps $f$ and $g$ are strictly increasing
  match (do
      let r0 := (kw [w!"both"] cs).getD cs
      let r1 := (kw [w!"the"] r0).getD r0
      let r2 := (kw [w!"parameter"] r1).getD r1
      let r3 ← kw [w!"maps"] r2 <|> kw [w!"map"] r2
      let (ms, r4) ← mapList 4 r3 []
      let r5 ← kw [w!"are", w!"strictly", w!"increasing"] r4 <|> kw [w!"is", w!"strictly", w!"increasing"] r4
      some (Clause.increasing ms, r5)) with
  | some res => some res
  | none =>
  -- the first|second ranges over $B$
  match (do
      let r ← kw [w!"the"] cs
      match r with
      | .w o :: r1 => do
        let k ← ordinal o
        let r2 ← kw [w!"ranges", w!"over"] r1
        let (b, r3) ← formula r2
        some (Clause.ranges k b, r3)
      | _ => none) with
  | some res => some res
  | none =>
  -- the maximum X [and the minimum Y] of F over all NOUNS $C$ with φ are each attained by exactly one NOUN
  match (do
      let item (r : List Chunk) : Option ((Bool × MT) × List Chunk) := do
        let r1 ← kw [w!"the"] r
        let (isMax, r2) ← (kw [w!"maximum"] r1).map (true, ·) <|> (kw [w!"minimum"] r1).map (false, ·)
        let (x, r3) ← formula r2
        some ((isMax, x), r3)
      let (i1, r1) ← item cs
      let (items, r2) : List (Bool × MT) × List Chunk := match (kw [w!"and"] r1).bind item with
        | some (i2, r') => ([i1, i2], r')
        | none => ([i1], r1)
      let r3 ← kw [w!"of"] r2
      let (f, r4) ← formula r3
      let r5 ← kw [w!"over", w!"all"] r4
      let ws := r5.takeWhile (fun (c : Chunk) => match c with | .w _ => true | _ => false)
      let noun := ws.filterMap (fun (c : Chunk) => match c with | .w w => some w | _ => none)
      let (vt, r6) ← mathChunk (r5.drop ws.length)
      let v ← match vt with | [.id v] => some v | _ => none
      let r7 ← kw [w!"with"] r6
      let (cond, r8) ← formula r7
      let r9 ← kw [w!"are", w!"each", w!"attained", w!"by", w!"exactly", w!"one"] r8 <|>
        kw [w!"is", w!"attained", w!"by", w!"exactly", w!"one"] r8
      let ws2 := r9.takeWhile (fun (c : Chunk) => match c with | .w _ => true | _ => false)
      if ws2.isEmpty then none else some (Clause.extremaOver items f noun v cond, r9.drop ws2.length) :
        Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- exactly one N $x$ with $φ$ satisfies $ψ$
  match kw [w!"exactly", w!"one"] cs with
  | some r => do
    let (noun, r1) ← wordsUntil [] 6 r [] <|> (do
      let words := r.takeWhile (fun c => match c with | .w _ => true | _ => false)
      some (words.filterMap (fun c => match c with | .w w => some w | _ => none), r.drop words.length))
    let (vt, r2) ← mathChunk r1
    let v ← match vt with | [.id v] => some v | _ => none
    let r3 ← kw [w!"with"] r2
    let (cond, r4) ← formula r3
    let r5 ← kw [w!"satisfies"] r4
    let (sat, r6) ← formula r5
    some (.exactlyOne noun v cond sat, r6)
  | none =>
  -- Every $x\in A$ satisfies $φ$ | Every NP satisfies|obeys φ
  match kw [w!"every"] cs with
  | some r =>
    (do
      let (ts, r1) ← mathChunk r
      let (vs, dom) ← binderMath ts
      let r2 ← kw [w!"satisfies"] r1 <|> kw [w!"obeys"] r1
      let (body, r3) ← formulaOrDisplay r2
      -- (several statements: read as `For every $x\in A$, CLAUSES`, see `everySatisfies`)
      if moreFormulas r3 then none else
      some (.every vs dom body, r3)) <|>
    (do
      let (np, r1) ← chunksUntil [w!"satisfies", w!"obeys"] r []
      let r2 ← kw [w!"satisfies"] r1 <|> kw [w!"obeys"] r1
      let (body, r3) ← formulaOrDisplay r2
      -- `… satisfies $φ$ for all $u,v\in A$`
      let (inner, r4) : List Bind × List Chunk := match (do
          let r' ← kw [w!"for", w!"all"] r3 <|> kw [w!"for", w!"every"] r3 <|> kw [w!"for", w!"each"] r3
          let (ts, r'') ← mathChunk r'
          let (vs, d) ← binderMath ts
          some (Bind.every vs d, r'')) with
        | some (b, r') => ([b], r')
        | none => ([], r3)
      if moreFormulas r4 then none else
      some (.everyNP np body inner, r4)) <|>
    (do
      let (np, r1) ← chunksUntil [w!"is"] r []
      let r2 ← kw [w!"is"] r1
      let (names, disj, r3) ← notionList r2
      some (.everyIs np names disj, r3)) <|>
    (do
      let (np, r1) ← chunksUntil [w!"is"] r []
      let r2 ← kw [w!"is"] r1
      -- (`every vertex of $G$ is of even degree`: a modifier that follows its noun; or an
      -- adjective with a formula, `every $\sigma$-open set is $\tau$-open`, `is open in $\tau$`)
      let mod := r2.takeWhile fun (c : Chunk) => match c with
        | .w w => ![w!"and", w!"or", w!"if", w!"then", w!"for", w!"whenever", w!"where", w!"since"].contains w
        | .m _ | .p 45 => true
        | _ => false
      let withFormula : Bool := match r2 with
        | .m _ :: .p 45 :: .w _ :: _ => true
        | _ => false
      match r2 with
      | .w w :: _ => if ![w!"of", w!"with", w!"without"].contains w && !withFormula then none
      | _ => if !withFormula then none
      if mod.isEmpty || !clauseEnd (r2.drop mod.length) then none
      some (.everyMod np mod, r2.drop mod.length))
  | none =>
  -- The maximum/minimum $F=m$ is attained only by SUBJ[, which REL]
  match kw [w!"the", w!"maximum"] cs, kw [w!"the", w!"minimum"] cs with
  | some r, _ | none, some r => do
    let isMax := (kw [w!"the", w!"maximum"] cs).isSome
    let (fv, r1) ← formula r
    -- `the maximum V of F is attained only by …`, or (after a maximum) `the minimum V only by …`
    let (ofF, r1) := match kw [w!"of"] r1 >>= formula with
      | some (fm, r') => (some fm, r')
      | none => (none, r1)
    let gapped := ofF.isNone && (kw [w!"only", w!"by"] r1).isSome
    let r2 ← kw [w!"is", w!"attained", w!"only", w!"by"] r1 <|> (if gapped then kw [w!"only", w!"by"] r1 else none)
    let (s, r3) ← subj r2
    let (atw, r3) := match punct 44 r3 >>= kw [w!"at", w!"which"] >>= formula with
      | some (m, r') => (some m, r')
      | none => (none, r3)
    let (rels, r5) ← match punct 44 r3 >>= kw [w!"which"] with
      | some r4 => relParts 4 r4 []
      | none => some ([], r3)
    if ofF.isSome || gapped || atw.isSome then some (.extremumOf isMax fv ofF s atw rels, r5)
    else some (.extremum isMax fv s rels, r5)
  | none, none =>
  -- its derivative $d$ is positive/negative for $φ$
  match kw [w!"its", w!"derivative"] cs with
  | some r => do
    let (d, r1) ← formula r
    let r2 ← kw [w!"is"] r1
    let (positive, r3) ← (match kw [w!"positive"] r2, kw [w!"negative"] r2 with
      | some r', _ => some (true, r') | none, some r' => some (false, r') | _, _ => none :
      Option (Bool × List Chunk))
    let r4 ← kw [w!"for"] r3
    let (cond, r5) ← formula r4
    some (.deriv d positive cond, r5)
  | none =>
  -- no N other than $x$ attains the maximum/minimum
  match kw [w!"no"] cs with
  | some r => do
    let (noun, r1) ← nounWords r
    let r2 ← kw [w!"other", w!"than"] r1
    let (x, r3) ← formula r2
    let r4 ← kw [w!"attains", w!"the"] r3
    let (isMax, r5) ← (match kw [w!"maximum"] r4, kw [w!"minimum"] r4 with
      | some r', _ => some (true, r') | none, some r' => some (false, r') | _, _ => none :
      Option (Bool × List Chunk))
    some (.noOther noun x isMax, r5)
  | none =>
  -- the map $λ$ sends $F$ to $G$
  match kw [w!"the", w!"map"] cs with
  | some r => do
    let (mp, r1) ← formula r
    let r2 ← kw [w!"sends"] r1
    let (fm, r3) ← formula r2
    let r4 ← kw [w!"to"] r3
    let (gm, r5) ← formula r4
    some (.sends mp fm gm, r5)
  | none =>
  -- only $x$ attains it
  match kw [w!"only"] cs with
  | some r => do
    let (x, r1) ← formula r
    let r2 ← kw [w!"attains", w!"it"] r1
    some (.onlyAttains x, r2)
  | none =>
  -- DISPLAY \qquad\text{for every NP}: the formula for every object of the noun phrase
  match (match cs with
      | .d ts _ :: rest => (displayParts ts).bind fun (m, np) => np.map fun np => (Clause.forEveryNP (.fact m) np, rest)
      | _ => none) with
  | some res => some res
  | none =>
  -- DISPLAY (and DISPLAY)*
  match display cs with
  | some (m, _, r) =>
    let rec more : Nat → List MT → List Chunk → Option (List MT × List Chunk)
      | 0, _, _ => none
      | g + 1, acc, rest =>
        match kw [w!"and"] rest >>= display with
        | some (m', _, r') => more g (m' :: acc) r'
        | none => some (acc.reverse, rest)
    match more 6 [m] r with
    | some ([m], r') => some (.fact m, r')
    | some (ms, r') => some (.fact (.conj ms), r')
    | none => none
  | none =>
  -- `$a$ and $b$ are positive`, `$x_1,\ldots,x_n$ are distinct`, `$r$ and $s$ are
  -- relatively prime`: each variable has the adjectives (or is of the noun), and the
  -- collective properties hold together
  match (do
      let (ts, r1) ← joinedVars cs
      let vars ← ((seqBound ts).bind fun (l, b) => if b.isEmpty then some [l] else none) <|> splitVars ts
      -- (a bound after the variables is not read here)
      if vars.length > 1 && vars.any (·.any fun t => (Math.relOf t).isSome) then none else
      let r2 ← kw [w!"are"] r1
      let ws0 := r2.takeWhile fun (c : Chunk) => match c with
        | .w w => ![w!"then", w!"for", w!"if", w!"whenever", w!"with", w!"such", w!"to", w!"from",
            w!"of", w!"in", w!"on", w!"by"].contains w
        | .p 45 => true
        | _ => false
      let r3 := r2.drop ws0.length
      -- (`relatively prime to $n$`, `distinct from $y$`: relations to another object)
      if (kw [w!"to"] r3).isSome || (kw [w!"from"] r3).isSome then none else
      -- `$f$ and $g$ are continuous on $[a,b]$`, `… differentiable at $x_0$`, `… closed in $X$`: the
      -- words with their phrase, for each of them, as `$f$ is continuous on $[a,b]$`
      let phrased : Option (List Clause × List Chunk) := do
        if vars.length < 2 || ws0.isEmpty then none
        -- (`at` is among the words, `on` and `in` after them)
        let (p, t, rest, words) ← match r3, ws0.getLast? with
          | .w p :: .m t :: rest, _ => some (p, t, rest, ws0)
          | .m t :: rest, some (.w p) => if p == w!"at" || p == w!"near" then some (p, t, rest, ws0.dropLast) else none
          | _, _ => none
        if words.isEmpty then none
        let ms ← vars.mapM readFormula
        if p == w!"on" || p == w!"over" then
          let (adjs, r4) ← adjectiveList 16 r2 []
          if r4.length > rest.length then none
          some (ms.map fun m => Clause.adjectives m adjs, r4)
        else if [w!"at", w!"in", w!"near"].contains p then
          if words.any (fun c => match c with | .w w => w == w!"and" | _ => false) then none
          let ph : List Chunk := words ++ [Chunk.w p, Chunk.m t]
          some (ms.map fun m => Clause.isA m ph false, rest)
        else none
      if let some (cs, r4) := phrased then some (Clause.both cs, r4) else
      let (ws, ps) := collectiveWords 8 ws0
      let isAnd (c : Chunk) : Bool := match c with | .w w => w == w!"and" | _ => false
      let ws := ((ws.dropWhile isAnd).reverse.dropWhile isAnd).reverse
      let together : List Clause ← if ps.isEmpty then some [] else (collectiveCond ps vars ws).map ([Clause.fact ·])
      let each : List Clause ← if ws.isEmpty then some [] else
        -- (`$p$ and $q$ are the even primes`: there are no others, `bothIs`)
        if (kw [w!"the"] ws).isSome then none else
        match vars with
        | [v] => (seqEach v ws).map ([·])
        | _ => vars.mapM fun v => (readFormula v).map fun m => Clause.isA m ws false
      match each ++ together with
      | [] => none
      | [c] => some (c, r3)
      | cs => some (.both cs, r3)) with
  | some res => some res
  | none =>
  -- `$n$ and $n+1$ are coprime`, `$a$ and $b+1$ are distinct`: two terms, together
  match (do
      let (a, r1) ← mathChunk cs
      let r2 ← kw [w!"and"] r1
      let (b, r3) ← mathChunk r2
      let r4 ← kw [w!"are"] r3
      let ma ← readFormula a
      let mb ← readFormula b
      let term (m : MT) : Bool := match m with | .chain _ (_ :: _) => false | _ => true
      if !(term ma && term mb) then none
      let ws0 := r4.takeWhile fun (c : Chunk) => match c with | .w _ | .p 45 => true | _ => false
      let (ws, ps) := collectiveWords 8 ws0
      -- (`$n$ and $n+1$ are consecutive integers`)
      if ps.isEmpty || !(ws.isEmpty || ps == [w!"consecutive"]) then none
      let c ← collectiveCond ps [a, b] ws
      some (if ws.isEmpty then Clause.fact c else .both [.isA ma ws false, .isA mb ws false, .fact c], r4.drop ws0.length)) with
  | some res => some res
  | none =>
  -- [the WORDS] $X$ is at most [the WORDS] $Y$
  match (do
      let (ns, l, r) ← namedTerm cs
      let (rel, r1) ← compareRel r
      let (ns', rr, r2) ← namedTerm r1 true
      -- (`$f$ is smaller than $g$ in the hazard rate order`: a stochastic order of the
      -- vocabulary, an adjective below)
      let isOrder := (do
        let r3 ← kw [w!"in", w!"the"] r2
        (r3.take 6).find? fun (c : Chunk) => match c with | .w w => w == w!"order" | _ => false).isSome
      if isOrder then none
      -- (membership, `lies in`, is the formula's `\in`. It and `divides` are about a polynomial itself, not its value)
      if rel == Rel.mem || rel == Rel.nmem || rel == Rel.dvd || rel == Rel.ndvd then
        return (withNouns (ns false ++ ns' false) (Clause.fact (.chain l [(rel, rr)])), r2)
      some (withNouns (ns true ++ ns' true) (Clause.compare l rel rr), r2)) with
  | some res => some res
  | none =>
  -- `the equation $x^4+y^4=z^4$ has no solution in positive integers`, `has a solution in
  -- integers`, `has infinitely many solutions in positive integers`, `has no integer
  -- solutions`: the unknowns of the equation, each a number of the noun
  match (do
      let r0 := (kw [w!"the"] cs).getD cs
      let r1 ← kw [w!"equation"] r0
      let (ts, r2) ← mathChunk r1
      let e ← readFormula ts
      let .chain _ [(.eq, _)] := e | none
      let r3 ← kw [w!"has"] r2
      let stops : List Codes := [w!"and", w!"or", w!"if", w!"for", w!"where", w!"since", w!"which", w!"such", w!"then",
        w!"whenever", w!"iff", w!"but", w!"so"]
      let inNoun (kind : Nat) (r : List Chunk) : Option (Clause × List Chunk) := do
        let r' ← kw [w!"in"] r
        let np := r'.takeWhile fun (c : Chunk) => match c with
          | .w w => !stops.contains w
          | .p 45 => true
          | _ => false
        if np.isEmpty then none
        some (Clause.solutions kind e np, r'.drop np.length)
      -- (`no integer solutions`: the numbers named before `solutions`)
      let named (kind : Nat) (r : List Chunk) : Option (Clause × List Chunk) := do
        let i ← r.findIdx? fun (c : Chunk) => match c with | .w w => w == w!"solutions" || w == w!"solution" | _ => false
        let ws := r.take i
        if ws.isEmpty || i > 2 then none
        let np : List Chunk ← match ws with
          | [.w a] =>
            if a == w!"integer" then some [.w w!"integers"]
            else if a == w!"rational" then some [.w w!"rational", .w w!"numbers"]
            else if a == w!"real" then some [.w w!"real", .w w!"numbers"]
            else none
          | [.w p, .w a] => if p == w!"positive" && a == w!"integer" then some [.w p, .w w!"integers"] else none
          | _ => none
        some (Clause.solutions kind e np, r.drop (i + 1))
      (do let r ← kw [w!"no", w!"solutions"] r3 <|> kw [w!"no", w!"solution"] r3; inNoun 0 r) <|>
      (do let r ← kw [w!"no"] r3; named 0 r) <|>
      (do let r ← kw [w!"a", w!"solution"] r3 <|> kw [w!"solutions"] r3; inNoun 1 r) <|>
      (do let r ← kw [w!"an"] r3 <|> kw [w!"a"] r3; named 1 r) <|>
      (do let r ← kw [w!"infinitely", w!"many", w!"solutions"] r3; inNoun 2 r) <|>
      (do let r ← kw [w!"infinitely", w!"many"] r3; named 2 r) : Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- `$f$ attains its maximum on $[a,b]$`: a point of the set where no value is larger
  match (do
      let (ts, r) ← mathChunk cs
      let f ← readFormula ts
      let r1 ← kw [w!"attains", w!"its"] r <|> kw [w!"attains", w!"a"] r
      let (isMax, r2) ← (kw [w!"maximum"] r1).map (true, ·) <|> (kw [w!"minimum"] r1).map (false, ·)
      -- (without a set: on the domain of `f`, `Doc.onOwnDomain`)
      let (d, r4) ← (do
        let r3 ← kw [w!"on"] r2 <|> kw [w!"in"] r2
        let (dts, r4) ← mathChunk r3
        some (← readFormula dts, r4)) <|>
        (if (kw [w!"on"] r2).isSome || (kw [w!"in"] r2).isSome || (kw [w!"at"] r2).isSome then none else some (.id w!"\\@domain", r2))
      let c : Codes := w!"\\attained"
      let x : Codes := w!"\\attaining"
      -- (`$|f|$ attains a maximum in $U$`: the modulus of the values)
      let at_ (v : Codes) : MT := match f with
        | .abs g => .abs (.app g [.id v])
        | g => .app g [.id v]
      some (Clause.fact (.quant false [c] d (.quant true [x] d (.chain (at_ x) [(if isMax then Rel.le else Rel.ge, at_ c)]))), r4) :
      Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- `$\sup A$ exists`, `$A$ has a maximum` (a minimum, a supremum, an infimum): the term
  -- is defined
  match (do
      let (ts, r) ← mathChunk cs
      let m ← readFormula ts
      match kw [w!"exists"] r with
      | some r1 => some (Clause.exists_ m, r1)
      | none =>
        let r1 ← kw [w!"has", w!"a"] r
        let (t, r2) ← (kw [w!"maximum"] r1).map (MT.extr true m, ·) <|> (kw [w!"minimum"] r1).map (MT.extr false m, ·) <|>
          (kw [w!"supremum"] r1).map (MT.bound true m, ·) <|> (kw [w!"infimum"] r1).map (MT.bound false m, ·) <|>
          (kw [w!"largest", w!"element"] r1).map (MT.extr true m, ·) <|> (kw [w!"smallest", w!"element"] r1).map (MT.extr false m, ·)
        some (Clause.exists_ t, r2) : Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- `$T$ has at least $2$ leaves`: the modifier `with at least $2$ leaves`
  match (do
      let (ts, r) ← mathChunk cs
      let s ← readFormula ts
      let r1 ← kw [w!"has"] r
      let (q, r1') ← (kw [w!"at", w!"least"] r1).map ([Chunk.w w!"at", Chunk.w w!"least"], ·) <|>
        (kw [w!"at", w!"most"] r1).map ([Chunk.w w!"at", Chunk.w w!"most"], ·) <|>
        (kw [w!"exactly"] r1).map ([Chunk.w w!"exactly"], ·)
      let (k, r2) ← mathChunk r1'
      let ws := r2.takeWhile fun (c : Chunk) => match c with
        | .w w => ![w!"and", w!"if", w!"for", w!"where", w!"since", w!"which", w!"such", w!"then", w!"whenever"].contains w
        | _ => false
      if ws.isEmpty then none
      -- (`at most $n$ roots in $K$`: the object of the last preposition)
      let ws := match ws.getLast?, r2.drop ws.length with
        | some (.w p), (.m x :: _) => if [w!"in", w!"over", w!"of", w!"on"].contains p then ws ++ [.m x] else ws
        | _, _ => ws
      let isA := Clause.isA s ([Chunk.w w!"with"] ++ q ++ [Chunk.m k] ++ ws) false
      -- (else the number of such objects of the subject, `$K$ has exactly two ideals`)
      let count : Option Clause := do
        let .num n ← readFormula k | none
        if n == 0 || n > 6 then none
        let mode := match q with
          | [.w w] => if w == w!"exactly" then 0 else 1
          | [_, .w w] => if w == w!"most" then 2 else 1
          | _ => 1
        let head := nounHead ws
        if head.isEmpty then none
        some (Clause.countNP (head ++ [Chunk.w w!"of", Chunk.m ts] ++ ws.drop head.length) mode n (some isA))
      -- (`elements of order $2$`: a formula after the words, which no modifier reads)
      let np' := r2.takeWhile fun (c : Chunk) => match c with
        | .w w => ![w!"and", w!"or", w!"if", w!"for", w!"where", w!"since", w!"which", w!"such", w!"then", w!"whenever"].contains w
        | .m _ => true
        | .p 45 => true
        | _ => false
      if np'.length > ws.length then
        match count with
        | some (.countNP cnp mode n _) =>
          let head := cnp.takeWhile fun (c : Chunk) => match c with | .w w => w != w!"of" | _ => true
          some (Clause.countNP (head ++ [Chunk.w w!"of", Chunk.m ts] ++ np'.drop (head.length)) mode n none, r2.drop np'.length)
        | _ => some (isA, r2.drop ws.length)
      else
      some (count.getD isA, r2.drop ws.length) : Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- `$G$ has $n-1$ edges`: the modifier `with $n-1$ edges` of the vocabulary
  match (do
      let (ts, r) ← mathChunk cs
      let s ← readFormula ts
      let r1 ← kw [w!"has"] r
      let (k, r2) ← mathChunk r1
      let ws := r2.takeWhile fun (c : Chunk) => match c with
        | .w w => ![w!"and", w!"if", w!"for", w!"where", w!"since", w!"which", w!"such", w!"then", w!"whenever"].contains w
        | _ => false
      if ws.isEmpty then none
      some (Clause.isA s ([Chunk.w w!"with", Chunk.m k] ++ ws) false, r2.drop ws.length) : Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- `$v_1,\ldots,v_n$ span $V$`, `$v$ and $w$ span $V$`: their set is a spanning set of it
  match (do
      let (ts, r) ← joinedVars cs
      let (noun, r1) ← (kw [w!"span"] r).map (w!"@spanning set", ·)
      let (xs, r2) ← mathChunk r1
      let x ← readFormula xs
      let fam ← match (seqBound ts).bind (fun (l, b) => if b.isEmpty then some l else none) with
        | some l => do
          let (y, _, lo, hi) ← seqVars l
          some (MT.app (.id w!"@familyofseq") [.id noun, x, .id y, lo, hi])
        | none => do
          let vars ← splitVars ts
          let ms ← vars.mapM readFormula
          some (MT.app (.id w!"@familyof") (.id noun :: x :: ms))
      some (Clause.fact fam, r2) : Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- `$X$ and $Y$ are independent`, `$X_1,\ldots,X_n$ are independent and identically
  -- distributed`: the collective condition of random variables
  match (do
      let (ts, r) ← joinedVars cs
      let r1 ← kw [w!"are"] r
      let (p, r2) ← ((kw [w!"independent", w!"and", w!"identically", w!"distributed"] r1 <|> kw [w!"iid"] r1).map (w!"iid", ·)) <|>
        ((kw [w!"mutually", w!"independent"] r1 <|> kw [w!"independent"] r1).map (w!"independent", ·)) <|>
        ((kw [w!"identically", w!"distributed"] r1).map (w!"identically distributed", ·))
      let vars ← ((seqBound ts).map fun _ => [ts]) <|> splitVars ts
      let c ← collectiveCond [p] vars []
      some (Clause.fact c, r2) : Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- `$G$ has no odd cycle`, `$G$ contains no triangle`: the modifier `without odd cycle`
  match (do
      let (ts, r) ← mathChunk cs
      let s ← readFormula ts
      let r1 ← kw [w!"has", w!"no"] r <|> kw [w!"contains", w!"no"] r <|> kw [w!"have", w!"no"] r <|> kw [w!"contain", w!"no"] r
      let within : List Chunk := if (kw [w!"contains"] r <|> kw [w!"contain"] r).isSome then [.w withinMark] else []
      let ws := r1.takeWhile fun (c : Chunk) => match c with
        | .w w => ![w!"and", w!"if", w!"for", w!"where", w!"since", w!"which", w!"such", w!"then", w!"whenever", w!"of", w!"in", w!"with"].contains w
        | .p 45 => true
        | _ => false
      if ws.isEmpty then none
      -- (`no cycle of odd length`: `of` and words, not an object)
      let ofWords := match r1.drop ws.length with
        | .w o :: rest@(.w _ :: _) =>
          if o != w!"of" then [] else
          .w o :: rest.takeWhile fun (c : Chunk) => match c with
            | .w w => ![w!"and", w!"if", w!"for", w!"where", w!"since", w!"which", w!"such", w!"then", w!"whenever", w!"of", w!"in", w!"with", w!"or", w!"iff"].contains w
            | _ => false
        | _ => []
      let ws := ws ++ ofWords
      -- (`no root in $K$`: with the object of `in`)
      let ws := match r1.drop ws.length with
        | .w p :: .m x :: _ => if p == w!"in" || p == w!"over" then ws ++ [.w p, .m x] else ws
        | _ => ws
      let isA := Clause.isA s ([Chunk.w w!"without"] ++ ws) false
      -- (else no such object of the subject: `$x$ has no square root`)
      let head := ws.takeWhile fun (c : Chunk) => match c with
        | .w w => ![w!"of", w!"in", w!"over", w!"with", w!"on"].contains w
        | .p 45 => true
        | _ => false
      let none' := if head.isEmpty then isA else
        Clause.countNP (head ++ [Chunk.w w!"of", Chunk.m ts] ++ ws.drop head.length ++ within) 2 0 (some isA)
      some (none', r1.drop ws.length) : Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- `$v$ has even degree`: a modifier `with even degree` (words only, without an article)
  match (do
      let (ts, r) ← mathChunk cs
      let s ← readFormula ts
      let r1 ← kw [w!"has"] r <|> kw [w!"have"] r
      let first ← match r1 with | .w w :: _ => some w | _ => none
      if [w!"a", w!"an", w!"no", w!"the", w!"exactly", w!"at", w!"one", w!"two", w!"some", w!"infinitely",
          w!"finitely", w!"only", w!"been", w!"to", w!"order", w!"index", w!"length"].contains first then none
      let ws := r1.takeWhile fun (c : Chunk) => match c with
        | .w w => ![w!"and", w!"if", w!"for", w!"where", w!"since", w!"which", w!"such", w!"then", w!"whenever", w!"of", w!"in", w!"with", w!"or", w!"iff", w!"that"].contains w
        | .p 45 => true
        | _ => false
      if ws.length < 2 then none
      -- (`has finite order`: `of finite order`, below, as the lexer reads it)
      if (match ws with
          | [.w a, .w q] => [w!"finite", w!"infinite", w!"prime", w!"odd", w!"even", w!"positive"].contains a &&
              [w!"order", w!"characteristic", w!"dimension", w!"index", w!"degree"].contains q
          | _ => false) then none
      let rest := r1.drop ws.length
      if (match rest with | .m _ :: _ => true | _ => false) then none
      some (Clause.isA s ([Chunk.w w!"with"] ++ ws) false, rest) : Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- `$G$ contains a Hamiltonian cycle`, `$G$ contains an element of order $2$`: an object of
  -- the subject, as with `has` (the noun's complement `of $G$`, after the noun's words); where
  -- the noun has no such complement (`$I$ contains a rational number`), or has its own (`$U$
  -- contains a neighbourhood of $x$`): an object contained in the subject
  match (do
      let (ts, r) ← mathChunk cs
      let _ ← readFormula ts
      let r1 ← kw [w!"contains"] r
      let r2 ← kw [w!"a"] r1 <|> kw [w!"an"] r1
      let np := r2.takeWhile fun (c : Chunk) => match c with
        | .w w => ![w!"and", w!"or", w!"if", w!"for", w!"where", w!"since", w!"which", w!"such", w!"then", w!"whenever", w!"that", w!"iff"].contains w
        | .m _ => true
        | .p 45 => true
        | _ => false
      let rest := r2.drop np.length
      let head := nounHead np
      if head.isEmpty || !(head.all fun (c : Chunk) => match c with | .w _ | .p 45 => true | _ => false) then none
      let tail := np.drop head.length
      let inIt := Clause.existsNP (np ++ [Chunk.w w!"contained", Chunk.w w!"in", Chunk.m ts]) false none
      let own : Bool := match tail with
        | .w o :: .m _ :: _ => o == w!"of"
        | _ => false
      if own then some (inIt, rest) else
      some (Clause.firstOf (Clause.existsNP (head ++ [Chunk.w w!"of", Chunk.m ts] ++ tail ++ [.w withinMark]) false none) inIt, rest) :
      Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- `$G$ has an even number of vertices of odd degree`: the number of those objects of the
  -- subject (the notion `number of … of $G$`) is even (odd)
  match (do
      let (ts, r) ← mathChunk cs
      let s ← readFormula ts
      let r1 ← kw [w!"has", w!"an"] r
      let (parity, r2) ← (kw [w!"even", w!"number", w!"of"] r1).map (w!"even", ·) <|>
        (kw [w!"odd", w!"number", w!"of"] r1).map (w!"odd", ·)
      let ws := r2.takeWhile fun (c : Chunk) => match c with
        | .w w => ![w!"and", w!"or", w!"if", w!"for", w!"where", w!"since", w!"which", w!"such", w!"then", w!"whenever", w!"iff"].contains w
        | .p 45 => true
        | _ => false
      if ws.isEmpty then none
      let items := ws.filterMap fun (c : Chunk) => match c with
        | .w w => some (MT.text (lower w))
        | _ => none
      -- (`2k` or `2k+1` for an integer `k`, whatever the vocabulary says of `even`)
      let n := MT.app (.id w!"@the") ([MT.text w!"number", .text w!"of"] ++ items ++ [.text w!"of", s])
      let k : Codes := w!"@k"
      let twoK := MT.mul (.num 2) (.id k)
      let rhs := if parity == w!"even" then twoK else MT.add twoK (.num 1)
      some (Clause.fact (.quant false [k] (.id w!"\\mathbb{Z}") (.chain n [(.eq, rhs)])), r2.drop ws.length) :
      Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- `$g$ has finite order`, `$G$ has order $n$`, `has dimension at most $3$`: the modifiers `of
  -- finite order`, `of order $n$` (as the lexer reads them; here for sentences made from others)
  match (do
      let (ts, r) ← mathChunk cs
      let s ← readFormula ts
      let r1 ← kw [w!"has"] r <|> kw [w!"have"] r
      let quantities := [w!"order", w!"characteristic", w!"dimension", w!"index", w!"degree"]
      let (adj, r2) : List Chunk × List Chunk := match r1 with
        | .w a :: r' => if [w!"finite", w!"infinite", w!"prime", w!"odd", w!"even", w!"positive"].contains a then ([.w a], r') else ([], r1)
        | _ => ([], r1)
      let .w q :: r3 := r2 | none
      if !quantities.contains q then none
      if !adj.isEmpty then some (Clause.isA s ([.w w!"of"] ++ adj ++ [.w q]) false, r3) else
      match r3 with
      | .m k :: r4 => some (Clause.isA s [.w w!"of", .w q, .m k] false, r4)
      | .w a :: .w b :: .m k :: r4 =>
        if a == w!"at" && (b == w!"most" || b == w!"least") then some (Clause.isA s [.w w!"of", .w q, .w a, .w b, .m k] false, r4) else none
      | _ => none : Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- `$S$ contains $x$`, `$S$ does not contain $x$`: `x` is an element of `S` (a subset, of a set
  -- of the same elements)
  match (do
      let (ts, r) ← mathChunk cs
      let s ← readFormula ts
      let (neg, r1) ← (kw [w!"contains"] r).map (false, ·) <|> (kw [w!"does", w!"not", w!"contain"] r).map (true, ·)
      let (us, r2) ← mathChunk r1
      let x ← readFormula us
      -- (a formula, not a condition)
      match x with
      | .chain _ (_ :: _) | .lnot _ | .land _ _ | .lor _ _ | .limp _ _ | .liff _ _ | .quant .. => none
      | _ => pure ()
      if !(clauseEnd r2 || (match r2 with | .w w :: _ => [w!"and", w!"for", w!"if", w!"then", w!"whenever", w!"since", w!"where"].contains w | _ => false)) then none
      let m := MT.app (.id w!"@contains") [s, x]
      some (Clause.fact (if neg then .lnot m else m), r2) : Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- `$n^2$ is congruent to $0$ or $1$ modulo $4$`: congruent to one of the values, modulo the one
  -- modulus
  match (do
      let (ts, r) ← mathChunk cs
      let s ← readFormula ts
      let r1 ← kw [w!"is", w!"congruent", w!"to"] r
      let .m a :: .w o :: .m b :: .w md :: .m m :: r2 := r1 | none
      if o != w!"or" || md != w!"modulo" then none
      if !clauseEnd r2 && !(match r2 with | .w w :: _ => [w!"and", w!"for", w!"if", w!"whenever"].contains w | _ => false) then none
      let one (v : List MTok) : Clause := Clause.isA s [.w w!"congruent", .w w!"to", .m v, .w w!"modulo", .m m] false
      some (Clause.orC (one a) (one b), r2) : Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- `$x$ is $0$ or $1$`, `$n$ is either $2$, $3$ or $5$`: equal to one of the values
  match (do
      let (ts, r) ← mathChunk cs
      let s ← readFormula ts
      let r1 ← kw [w!"is"] r
      let r1 := (kw [w!"either"] r1).getD r1
      let value (cs : List Chunk) : Option (MT × List Chunk) := do
        let .m k :: rest := cs | none
        -- (`$2$-colorable`: a word with a formula)
        if (match rest with | .p 45 :: _ => true | _ => false) then none
        let v ← readFormula k
        -- (a value, not a condition: `… or $x^2>0$` is another clause)
        match v with
        | .chain _ (_ :: _) | .lnot _ | .land _ _ | .lor _ _ | .limp _ _ | .liff _ _ | .quant .. | .text _ => none
        | _ => some (v, rest)
      let ends (r : List Chunk) : Bool := clauseEnd r || (match r with
        | .w w :: _ => [w!"and", w!"for", w!"if", w!"then", w!"whenever", w!"since", w!"where"].contains w
        | _ => false)
      let rec vals : Nat → List Chunk → List MT → Option (List MT × List Chunk)
        | 0, _, _ => none
        | f + 1, cs, acc => do
          let (v, rest) ← value cs
          let acc := acc ++ [v]
          match rest with
          | .w o :: rest' | .p 44 :: .w o :: rest' =>
            if o != w!"or" then none else
            let (v', r') ← value rest'
            if !ends r' then none else some (acc ++ [v'], r')
          | .p 44 :: rest' => vals f rest' acc
          | _ => none
      let (vs, r2) ← vals (r1.length + 1) r1 []
      let eqs := vs.map fun v => MT.chain s [(.eq, v)]
      let some first := eqs.head? | none
      some (Clause.fact ((eqs.drop 1).foldl MT.lor first), r2) : Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- `$A$ has determinant $0$`, `$A$ has trace zero`: the value of a notion of the subject
  -- (`the determinant of $A$ is $0$`; a notion only, the words are no noun of its objects)
  match (do
      let (ts, r) ← mathChunk cs
      let s ← readFormula ts
      let r1 ← kw [w!"has"] r <|> kw [w!"have"] r
      let ws := r1.takeWhile fun (c : Chunk) => match c with
        | .w w => ![w!"zero", w!"at", w!"less", w!"greater", w!"more", w!"fewer"].contains w
        | .p 45 => true
        | _ => false
      if ws.isEmpty || ws.length > 3 then none
      if ws.any (fun (c : Chunk) => match c with
          | .w w => [w!"a", w!"an", w!"the", w!"no", w!"at", w!"exactly", w!"more", w!"less", w!"fewer", w!"only", w!"precisely",
              w!"one", w!"two", w!"three", w!"finite", w!"infinite", w!"and", w!"or", w!"if", w!"zero", w!"many", w!"some", w!"all",
              w!"its", w!"his", w!"their"].contains w
          | _ => false) then none
      let words : List MT := ws.filterMap fun (c : Chunk) => match c with | .w w => some (MT.text w) | _ => none
      if words.length != ws.length then none
      let the := MT.app (.id w!"@the") (words ++ [.text w!"of", s])
      -- (`has chromatic number at most $2$`: a bound on the value)
      let bound : Option (Rel × List Chunk) := match r1.drop ws.length with
        | .w a :: .w b :: rest =>
          if a == w!"at" && b == w!"most" then some (.le, rest)
          else if a == w!"at" && b == w!"least" then some (.ge, rest)
          else if a == w!"less" && b == w!"than" then some (.lt, rest)
          else if a == w!"greater" && b == w!"than" then some (.gt, rest)
          else none
        | _ => none
      if let some (rel, .m k :: r2) := bound then
        let v ← readFormula k
        if !clauseEnd r2 then none
        return (Clause.fact (.chain the [(rel, v)]), r2)
      match r1.drop ws.length with
      | .m k :: r2 =>
        let v ← readFormula k
        -- (`has determinant $1$ or $-1$`: one of the values)
        match r2 with
        | .w o :: .m k2 :: r3 =>
          if o != w!"or" || !clauseEnd r3 then none
          let v2 ← readFormula k2
          some (Clause.fact (.lor (.chain the [(.eq, v)]) (.chain the [(.eq, v2)])), r3)
        | _ =>
          if !clauseEnd r2 then none
          some (Clause.fact (.chain the [(.eq, v)]), r2)
      | .w z :: r2 =>
        if z != w!"zero" || !clauseEnd r2 then none
        some (Clause.isA the [.w z] false, r2)
      | _ => none : Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- `$K$ has exactly two ideals`, `$G$ has at least two elements of order $2$`, `$R$ has at
  -- most one maximal ideal`: the number of such objects of the subject, a number word
  match (do
      let (ts, r) ← mathChunk cs
      let r1 ← kw [w!"has"] r
      let (mode, r2) ← (kw [w!"exactly"] r1).map (0, ·) <|> (kw [w!"at", w!"least"] r1).map (1, ·) <|>
        (kw [w!"at", w!"most"] r1).map (2, ·)
      -- (`two`, …, after `exactly`, is `$2$` already)
      let (k, r3) ← match r2 with
        | .w nw :: r3 => (smallNumbers.findIdx? (· == nw)).map fun i => (i + 1, r3)
        | .m kt :: r3 => match readFormula kt with
          | some (.num n) => if n == 0 || n > 6 then none else some (n, r3)
          | _ => none
        | _ => none
      -- (`exactly one`: the unique object, read below)
      if mode == 0 && k == 1 then none
      let np := r3.takeWhile fun (c : Chunk) => match c with
        | .w w => ![w!"and", w!"or", w!"if", w!"for", w!"where", w!"since", w!"which", w!"such", w!"then", w!"whenever"].contains w
        | .m _ => true
        | .p 45 => true
        | _ => false
      let rest := r3.drop np.length
      let head := nounHead np
      if head.isEmpty || !(head.all fun (c : Chunk) => match c with | .w _ | .p 45 => true | _ => false) then none
      if (readFormula ts).isNone then none
      some (Clause.countNP (head ++ [Chunk.w w!"of", Chunk.m ts] ++ np.drop head.length) mode k none, rest) :
      Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- `$f$ has a [unique] fixed point`, `$G$ has an element of order $2$`: there is such an
  -- object of the subject (the noun's complement `of $f$`, after the noun's words)
  match (do
      let (ts, r) ← mathChunk cs
      let r1 ← kw [w!"has"] r
      let (unique, r2) ← (kw [w!"a", w!"unique"] r1).map (true, ·) <|> (kw [w!"exactly", w!"one"] r1).map (true, ·) <|>
        (kw [w!"a"] r1).map (false, ·) <|> (kw [w!"an"] r1).map (false, ·)
      -- (not past `or`, `… or $n$ is prime`: another clause)
      let np := r2.takeWhile fun (c : Chunk) => match c with
        | .w w => ![w!"and", w!"or", w!"if", w!"for", w!"where", w!"since", w!"which", w!"such", w!"then", w!"whenever"].contains w
        | .m _ => true
        | .p 45 => true
        | _ => false
      let rest := r2.drop np.length
      let head := nounHead np
      if head.isEmpty || !(head.all fun (c : Chunk) => match c with | .w _ | .p 45 => true | _ => false) then none
      -- (`$x$ has a limit`: words about the formula's value, not a noun with a complement)
      if (readFormula ts).isNone then none
      some (Clause.existsNP (head ++ [Chunk.w w!"of", Chunk.m ts] ++ np.drop head.length) unique none, rest) :
      Option (Clause × List Chunk)) with
  | some res => some res
  | none =>
  -- SUBJ is the only N with $φ$ (and $ψ$)* | SUBJ is <words> of OBJ
  match subj cs with
  | some (s, r) =>
    match kw [w!"is", w!"the", w!"only"] r with
    | some r1 => do
      -- `the only NOUN with $\alpha=s$`, or with a variable: `the only NOUN $C$ with $\alpha(C)=s$`
      let ws := r1.takeWhile (fun c => match c with | .w v => v != w!"with" | _ => false)
      let noun := ws.filterMap (fun c => match c with | .w w => some w | _ => none)
      let (var, r2) := match r1.drop ws.length with
        | .m [.id v] :: rest => (some v, rest)
        | rest => (none, rest)
      if noun.isEmpty then none else
      let r3 ← kw [w!"with"] r2
      let (c1, r4) ← formula r3
      match kw [w!"and"] r4 >>= formula with
      | some (c2, r5) => some (.onlyWith s noun [c1, c2] var, r5)
      | none => some (.onlyWith s noun [c1] var, r4)
    | none =>
    match kw [w!"is"] r with
    | some r1 =>
      -- `the sum of the degrees of the vertices of $G$ is twice the number of edges of $G$`:
      -- twice (three times) a notion or a formula
      let multiple : Option (Clause × List Chunk) := match s, r1 with
        | .math lhs, .w tw :: r2 => do
          let k ← if tw == w!"twice" then some 2 else if tw == w!"thrice" then some 3 else none
          let (m, r3) ← (match r2 with
            | .w _ :: _ => notionSubj r2 true
            | _ => formula r2)
          some (.fact (.chain lhs [(.eq, .mul (.num k) m)]), r3)
        | _, _ => none
      match multiple with
      | some res => some res
      | none =>
      -- `the order of $G$ is $6$`: a notion subject equal to a term
      let isTerm : Option (Clause × List Chunk) := match s, r1 with
        | .math (.app (.id t) items), .m ts :: r2 =>
          if t != w!"@the" then none else do
          let m ← readFormula ts
          match m with
          | .chain _ _ => none
          | _ =>
            let ends := match r2 with
              | [] => true
              | .p c :: _ => c != 45
              | .w w :: _ => [w!"and", w!"if", w!"for", w!"where", w!"since", w!"so", w!"because", w!"when",
                  w!"whenever", w!"then", w!"which", w!"provided"].contains w
              | _ => false
            if ends then some (.fact (.chain (.app (.id t) items) [(.eq, m)]), r2) else none
        | _, _ => none
      match isTerm with
      | some res => some res
      | none =>
      -- (`is of measure zero`, where no object follows `of`: an adjective of the
      -- vocabulary, below)
      match (do
          let (phrase, r2) ← wordsUntil [w!"of"] 8 r1 []
          -- (`is of the same order as $g$`: an adjective that begins with `of`, below)
          if phrase.isEmpty then none
          -- (`is fixed by every element of $H$`: the object goes with the noun after `by`, below)
          if ((List.range phrase.length).any fun i => phrase[i]? == some w!"by" &&
              (match phrase[i + 1]? with
                | some q => [w!"every", w!"each", w!"some", w!"a", w!"an", w!"any", w!"no"].contains q
                | none => false)) then none
          let r3 ← kw [w!"of"] r2
          let (o, r4) ← obj r3
          -- (a phrase that goes on after its object, `is a periodic point of $f$ of period
          -- $n$`, `is a minimizer of $f$ on $[a,b]$`, is a noun phrase of the vocabulary, below)
          if (kw [w!"of"] r4 <|> kw [w!"on"] r4 <|> kw [w!"with"] r4).isSome then none
          -- (`… with right-hand side $f$`: the object stopped at a hyphen; `… with coefficients
          -- $1$ and $1$`: the last argument of the phrase follows)
          if listContinues r4 then none
          -- (`is not a divisor of $m$ and not even`: each predicate has its own `not`, below)
          if (kw [w!"not"] r1).isSome && (kw [w!"and", w!"not"] r4 <|> kw [w!"or", w!"not"] r4).isSome then none
          if (match r4 with
              | .p 45 :: _ => true
              | .w a :: .m _ :: rest =>
                (a == w!"and" && (match rest with | .w v :: _ => phraseGoesOn v | _ => true)) ||
                -- (`… of $f$ from $a$`: the phrase goes on with a preposition)
                [w!"from", w!"to", w!"at", w!"in", w!"under", w!"over", w!"between"].contains a
              -- (`… with kernel $K$ and right-hand side $g$`: the phrase goes on with another
              -- argument)
              | .w a :: .w b :: _ =>
                (a == w!"and" && b != w!"that" && b != w!"so" && b != w!"hence" && b != w!"thus") ||
                [w!"from", w!"to", w!"at", w!"in", w!"under", w!"over", w!"between", w!"up"].contains a
              | _ => false) then none
          -- (or, where the words before `of` are no phrase of their own, the noun phrase with
          -- its modifiers: `$B$ is a finite subset of $X$`, `… is a blob of $X$`)
          match s with
          | .math f =>
            let np := r1.take (r1.length - r4.length)
            let (neg, np) := match kw [w!"not"] np with | some r => (true, r) | none => (false, np)
            some (Clause.firstOf (Clause.pred s phrase o) (Clause.isA f np neg), r4)
          | _ => some (Clause.pred s phrase o, r4)) with
      | some res => some res
      | none =>
        -- `$X$ is [not] a|an NP`, `$X$ is [not] ADJ`: the vocabulary's nouns and adjectives
        match s with
        | .math f => do
          let (neg, r2) := match kw [w!"not"] r1 with | some r' => (true, r') | none => (false, r1)
          -- (`is not both even and odd`: not a noun phrase, the negation of both of them)
          if (kw [w!"both"] r2).isSome then none
          let (np, r3) ← untilClauseEnd 32 r2 []
          -- (`is not prime and not even`: neither of them)
          if let some (both, ms) := (if neg then notMembers np else none) then
            let cs := ms.map fun m => isNP f m true
            return (if both then .both cs else (cs.drop 1).foldl Clause.orC (cs.headD (isNP f np true)), r3)
          -- `$v$ is a solution of … and a solution of …`: two noun phrases of the same object
          let andA := (List.range np.length).find? fun i => i > 0 && match (np[i]? : Option Chunk), (np[i+1]? : Option Chunk) with
            | some (Chunk.w a), some (Chunk.w b) => a == w!"and" && (b == w!"a" || b == w!"an")
            | _, _ => false
          if let some i := andA then
            if !neg then
              return (.both [.isA f (np.take i) false, .isA f (np.drop (i + 1)) false], r3)
          -- `$Q_t$ is a copula with $D(Q_t)=0$ [and $R(Q_t)=\sqrt t$]`: what follows `with`
          -- is said of the same object, as further clauses (a statement after `with`; an
          -- object, `is composing trivially with $g$`, is the argument of the phrase)
          let withAt := np.findIdx? fun c => match c with | .w v => v == w!"with" | _ => false
          let states (m : MT) : Bool := match m with
            | .chain _ (_ :: _) | .lor _ _ | .land _ _ | .lnot _ | .limp _ _ | .liff _ _ | .quant _ _ _ _ => true
            | _ => false
          -- (`$x$ is the integer with $2x=2$ and $x>0$`: the conditions on `x` say which integer it is, `Compile.theNoun`)
          let definite := match np.head? with | some (.w t) => t == w!"the" | _ => false
          if definite && np.any (fun c => match c with | .w w => [w!"with", w!"such", w!"satisfying"].contains w | _ => false) then
            let onSubject (ts : List MTok) : Bool := match f with
              | .id v => (readFormula ts).any fun m => states m && MT.mentions v 64 m
              | _ => false
            -- (also `… and $xe=x$ for all $x\in G$`, `everyNPAfter`, and `… and $x>0$ if and only if $x=2$`)
            let ends (r : List Chunk) : Bool := clauseEnd r || (kw [w!"and"] r <|> kw [w!"if", w!"and", w!"only", w!"if"] r <|> kw [w!"iff"] r).isSome ||
              match r with | .w u :: .w q :: _ => u == w!"for" && [w!"all", w!"every", w!"each", w!"any", w!"some"].contains q | _ => false
            let rec andOnSubject : Nat → List Chunk → List Chunk → List Chunk × List Chunk
              | 0, np, r => (np, r)
              | g + 1, np, r => match r with
                | .w a :: .m us :: r' => if a == w!"and" && onSubject us && ends r' then andOnSubject g (np ++ [.w a, .m us]) r' else (np, r)
                | _ => (np, r)
            let (np, r3) := match np.getLast? with | some (.m ts) => if onSubject ts then andOnSubject 4 np r3 else (np, r3) | _ => (np, r3)
            return (if withAt.isSome then .isA f np neg else isNP f np neg, r3)
          match withAt with
          | some i =>
            match np.drop (i + 1) with
            | [.m ts] =>
              if neg || i == 0 || !((readFormula ts).any states) then
                (if np.isEmpty then none else some (.isA f np neg, r3))
              else some (.isA f (np.take i) false, [.w w!"and", .m ts] ++ r3)
            | _ => if np.isEmpty then none else some (.isA f np neg, r3)
          | none => if np.isEmpty then none else some (isNP f np neg, r3)
        | _ => none
    | none =>
    match s, kw [w!"increases", w!"bijectively", w!"from"] r with
    | .math f, some r1 => do
      let (a, r2) ← formula r1
      let r3 ← kw [w!"onto"] r2
      let (b, r4) ← formula r3
      some (.increases f a b, r4)
    | _, _ =>
    -- $φ$ [for every $x\in A$] [, with equality only at $x=a$]
    match s with
    | .math f =>
      -- `$φ$ implies [that] $ψ$`: the statement `φ ⇒ ψ`, with the statements that `and` or `or`
      -- join to `ψ` without a comma (a clause in words after them is not read)
      let (f, r) : MT × List Chunk := match (do
          let r1 ← kw [w!"implies", w!"that"] r <|> kw [w!"implies"] r
          let (q, r2) ← formulaJoin r1
          if (kw [w!"and"] r2).isSome || (kw [w!"or"] r2).isSome then none
          some (MT.limp f q, r2)) with
        | some res => res
        | none => (f, r)
      -- `$φ$ for $ψ$`, with a relation `ψ` that is no membership (`for $v\ge\frac12$`), or with several ranges (`for $x\ge1$ and $y\ge1$`)
      match (do
          let r1 ← kw [w!"for"] r
          let (c, r2) ← formula r1
          match c with
          | .chain _ rs =>
            if rs.all (fun (rel, _) => rel == .lt || rel == .le || rel == .gt || rel == .ge || rel == .ne)
            then some (c, r2) else none
          | _ => none) with
      | some (c, r2) => (moreRanges 6 (MT.names 64 f ++ MT.names 64 c) c r2).map fun (c, r3) => (Clause.forCond f c, r3)
      | none =>
      -- `$φ$ whenever $ψ$ and $χ$`
      if (kw [w!"whenever"] r).isSome then (kw [w!"whenever"] r >>= wheneverCond).map fun (c, r2) => (Clause.forCond f c, r2) else
      -- (a letter without a domain, `for all $x$`: a real number, or a natural number for an
      -- index of a subscript, `a_n\ge0` for all `n`)
      let bare (ts : List MTok) : Option (List Codes × MT) :=
        match lettersAlone ts with
        | some (v :: vs) =>
          let nat := (v :: vs).all fun w => mtIndexedBy w 16 f
          -- (`for every $n$` of no index of a sequence: nothing says what `n` is, `aloneIssue`)
          -- (and the terms with the letter say where it lies, `valueDom`, also those of a condition: `for every $x$ with $f(x)=0$`)
          let dflt : MT := if nat then .id w!"\\mathbb{N}" else if (v :: vs).any Math.isIndexLetter then Math.alone Math.unstatedReals
            else Math.alone (.id w!"\\mathbb{R}")
          let says : List MT := f :: ((r : List Chunk).take 16).filterMap fun (c : Chunk) => match c with | .m ts => readFormula ts | _ => none
          some (v :: vs, Math.valueDom dflt (v :: vs) (.conj says))
        | _ => none
      -- `$φ$ for some integer $k$`, `… for some $x\in A$`, `… for some integers $p$ and $q$ with
      -- $q\ne0$`, `… for some $x$`: there is such an object, with `φ`
      match (do
          let r1 ← kw [w!"for", w!"some"] r
          let one (cs : List Chunk) : Option (Bind × List Chunk) := everyBinders cs <|> (do
            let (ts, r2) ← mathChunk cs
            let (vs, d) ← bare ts
            some (Bind.every vs d, r2))
          let (b, under, r2) ← someBinders one r1
          let c := Clause.scoped f [] none none
          some (Clause.thereIs b (match under with | some b' => Clause.under b' c | none => c), r2)) with
      | some res => some res
      | none =>
      let (vars, dom, r1) := match kw [w!"for", w!"every"] r <|> kw [w!"for", w!"all"] r <|> kw [w!"for", w!"each"] r with
        | some r' => match mathChunk r' with
          | some (ts, r'') => match binderMath ts, bare ts with
            | some (vs, d), _ => (vs, some d, r'')
            | none, some (vs, d) =>
              -- (`for all $x$ and $y\in A$`: the terms with `x` say where it lies, or nothing does)
              let d : MT := match sharedSet ts r'' with
                | some y => (match d with
                  | .app (.id s) (_ :: uses) => if s == w!"@values" then MT.app (.id s) (Math.alone (Math.shared y) :: uses) else Math.alone (Math.shared y)
                  | _ => Math.alone (Math.shared y))
                | none => d
              (vs, some d, r'')
            | none, none => ([], none, r)
          | none => ([], none, r)
        | none => ([], none, r)
      -- (`for all $x<y$ and $x>0$`: a range of the letters of the first group is a condition on them)
      let known : List Codes := vars ++ (dom.map (MT.names 64)).getD []
      let (onFirst, r1) : Option MT × List Chunk := if vars.isEmpty then (none, r1) else
        match (do
            let (ts, r2) ← kw [w!"and"] r1 >>= mathChunk
            let c ← rangeOn known ts
            if ownCondition r2 then none else some (c, r2)) with
        | some (c, r2) => (some c, r2)
        | none => (none, r1)
      -- (`for all $x,y$ and $t\in[0,1]$`: the second group inside the first)
      let second : Option (List Codes × MT × List Chunk) := do
        if vars.isEmpty then none
        let r2 ← kw [w!"and", w!"all"] r1 <|> kw [w!"and", w!"every"] r1 <|> kw [w!"and"] r1
        let (ts, r3) ← mathChunk r2
        let (vs, d) ← binderMath ts <|> bare ts
        if vs.any vars.contains then none
        some (vs, d, r3)
      -- (`for every $x\in A$ with $ψ$`, `… such that $ψ$`: of those with `ψ`; after a second
      -- group the condition is about the letters of both, inside the second)
      let r1' := match second with | some (_, _, r3) => r3 | none => r1
      let (f, r1') := if vars.isEmpty then (f, r1') else match withConds r1' with
        | some (ψ, r2) => (MT.limp ψ f, r2)
        | none => (f, r1')
      let (f, r1) := match second with
        | some (vs, d, _) => (MT.quant true vs d f, r1')
        | none => (f, r1')
      let f := match onFirst with | some c => MT.limp c f | none => f
      match punct 44 r1 >>= kw [w!"with", w!"equality", w!"only", w!"at"] with
      | some r2 => do
        let (at_, r3) ← formula r2
        some (.scoped f vars dom (some at_), r3)
      | none => some (.scoped f vars dom none, r1)
    | _ => none
  | none => none

/-- The words after a formula that are no verb of the article: they go on with the sentence,
or begin a form of a clause. -/
def verbStops : List Codes :=
  [w!"is", w!"are", w!"was", w!"were", w!"be", w!"has", w!"have", w!"does", w!"do", w!"and", w!"or", w!"if",
   w!"iff", w!"for", w!"where", w!"when", w!"whenever", w!"since", w!"because", w!"as", w!"then", w!"with",
   w!"such", w!"so", w!"hence", w!"thus", w!"holds", w!"hold", w!"in", w!"on", w!"at", w!"of", w!"to", w!"from",
   w!"by", w!"over", w!"under", w!"which", w!"that", w!"provided", w!"unless", w!"but", w!"while", w!"whereas",
   w!"respectively", w!"not", w!"the", w!"a", w!"an", w!"every", w!"each", w!"all", w!"some", w!"no", w!"we",
   w!"it", w!"there", w!"exists", w!"exist", w!"only", w!"also", w!"can", w!"cannot", w!"must", w!"will", w!"may",
   -- (the wordings that the lexer replaces, `chunkForms`)
   w!"converges", w!"diverges", w!"converge", w!"diverge"]

/-- The words that end the words of a verb: what goes on with the sentence (a preposition
is a word of the verb, `commutes with`). -/
def verbEnds : List Codes :=
  [w!"is", w!"are", w!"was", w!"were", w!"be", w!"has", w!"have", w!"does", w!"do", w!"and", w!"or", w!"if",
   w!"iff", w!"for", w!"where", w!"when", w!"whenever", w!"since", w!"because", w!"then", w!"such", w!"so",
   w!"hence", w!"thus", w!"which", w!"that", w!"provided", w!"unless", w!"but", w!"while", w!"whereas", w!"not",
   w!"the", w!"a", w!"an", w!"every", w!"each", w!"all", w!"some", w!"no", w!"only", w!"also", w!"neither", w!"any", w!"both", w!"either"]

/-- The words of a verb at the head of `cs`: up to three, the first no word of `verbStops`,
none of `verbEnds`. -/
def verbWords (cs : List Chunk) : Option (List Codes × List Chunk) :=
  let ws : List Codes := (cs.takeWhile fun (c : Chunk) => match c with
    | .w w => !verbEnds.contains w
    | _ => false).filterMap fun (c : Chunk) => match c with | .w w => some w | _ => none
  match ws with
  | [] => none
  | w :: _ => if ws.length > 3 || verbStops.contains w then none else some (ws, cs.drop ws.length)

/-- A noun phrase with its letter: its own, where it stands after the words of its head,
else `x` there (`upper bound of $A$` as `upper bound $x$ of $A$`). -/
def npWithLetter (x : Codes) (np : List Chunk) : Option (List Chunk × Codes) := do
  let stops := [w!"of", w!"in", w!"on", w!"over", w!"to", w!"from", w!"with", w!"at", w!"by", w!"for", w!"that",
    w!"which", w!"whose", w!"such", w!"containing", w!"dividing", w!"than", w!"modulo", w!"through", w!"between",
    w!"without", w!"into", w!"onto", w!"under", w!"except"]
  if !(np.all fun c => match c with | .w _ | .m _ | .p 45 => true | _ => false) then none
  -- (the words of the head: up to a preposition, a clause, a formula, or a word on `-ing`
  -- with a formula as its object, `real number dominating $1$`)
  let ing (i : Nat) : Bool := i > 0 && (match np[i]?, np[i + 1]? with
    | some (.w w), some (.m _) => w.length > 4 && w.drop (w.length - 3) == w!"ing"
    | _, _ => false)
  let k := ((List.range np.length).find? fun i => ing i || (match np[i]? with
    | some (.w w) => stops.contains w
    | some (.p 45) => false
    | _ => true)).getD np.length
  let front := np.take k
  if front.isEmpty then none
  match np.drop k with
  | .m [.id y] :: _ => some (np, y)
  | rest => some (front ++ [.m [.id x]] ++ rest, x)

/-- `$x$ VERBs [WORD] $y$`, `$x$ does not VERB [WORD] $y$`, `$x$ and $y$ VERB [WORD] $z$`,
and without an object (`$x$ VERBs`): a verb, which the article defines if the clause is to
be read. The object may be every object or some object of a
noun phrase (`$a$ VERBs every NP`, `$a$ VERBs a NP`), where the verb is not negated. -/
def verbClauseWith (relClause : List Chunk → Option Clause) (cs : List Chunk) : Option (Clause × List Chunk) := do
  let .m ts :: r := cs | none
  let s ← readFormula ts
  let isTerm (m : MT) : Bool := match m with
    | .chain _ _ | .quant _ _ _ _ | .limp _ _ => false
    | _ => true
  if !isTerm s then none
  -- (a second subject: `$x$ and $y$ VERB $z$`)
  let (s2, r) : Option MT × List Chunk := match r with
    | .w a :: .m ts2 :: r' =>
      if a != w!"and" then (none, r) else
      match readFormula ts2 with
      | some m => if isTerm m then (some m, r') else (none, r)
      | none => (none, r)
    | _ => (none, r)
  let (neg, r1) : Bool × List Chunk := match (if s2.isSome then kw [w!"do", w!"not"] r else kw [w!"does", w!"not"] r) with
    | some r' => (true, r')
    | none => (false, r)
  let (ws, r2) ← verbWords r1
  let base := neg || s2.isSome
  -- (the object of a noun phrase: `every NP`, the verb of each; `a NP`, `some NP`: of one)
  let quantObj : Option (Clause × List Chunk) := do
    let .w q :: r := r2 | none
    -- (`does not VERB any NP`: none of them; `not` before `every` or `a` says not which)
    let noneOf := neg && q == w!"any"
    let univ := q == w!"every" || q == w!"each" || noneOf
    if !univ && ![w!"some", w!"a", w!"an"].contains q then none
    if neg && !noneOf then none
    let ends := [w!"and", w!"or", w!"if", w!"iff", w!"then", w!"when", w!"whenever", w!"since", w!"because", w!"so",
      w!"hence", w!"thus", w!"but", w!"while", w!"whereas", w!"is", w!"are", w!"has", w!"have", w!"does", w!"do",
      w!"not", w!"where", w!"unless", w!"provided"]
    let npc := r.takeWhile fun c => match c with
      | .w w => !ends.contains w
      | .m _ | .p 45 => true
      | _ => false
    -- (`every NP that VERBs …`: the noun phrase before `that`, and the clause about its object)
    let relAt : Option Nat := npc.findIdx? fun c => match c with | .w w => w == w!"that" || w == w!"which" | _ => false
    let withRel : Option (List Chunk × Codes × Clause) := do
      let i ← relAt
      let (np, x) ← npWithLetter w!"\\verbobj" (npc.take i)
      let rc ← relClause ([.m [.id x]] ++ npc.drop (i + 1) ++ [.p 46])
      some (np, x, rc)
    let (np, x, rel) : List Chunk × Codes × Option Clause ← match withRel with
      | some (np, x, rc) => some (np, x, some rc)
      | none => (npWithLetter w!"\\verbobj" npc).map fun (np, x) => (np, x, none)
    if noneOf && s2.isSome then none
    let one (sx : MT) : Clause := .verb sx ws (some (.id x)) noneOf base
    let inner : Clause := match s2 with
      | some y => .both [one s, one y]
      | none => one s
    let c : Clause := match univ, rel with
      | true, some rc => .forEveryNP (.ifClause rc inner) np
      | true, none => .forEveryNP inner np
      | false, some rc => .existsNP np false (some (.both [rc, inner]))
      | false, none => .existsNP np false (some inner)
    some (c, r.drop npc.length)
  if let some res := quantObj then return res
  -- (`$x$ VERBs neither $y$ nor $z$`: not the one and not the other)
  let neither : Option (Clause × List Chunk) := match r2 with
    | .w n :: .m ys :: .w o :: .m zs :: r3 =>
      if neg || s2.isSome || n != w!"neither" || o != w!"nor" then none else
      match readFormula ys, readFormula zs with
      | some y, some z =>
        if isTerm y && isTerm z then some (.both [.verb s ws (some y) true base, .verb s ws (some z) true base], r3) else none
      | _, _ => none
    | _ => none
  if let some res := neither then return res
  let (o, r3) : Option MT × List Chunk ← match r2 with
    | .m ots :: r3 => do
      let m ← readFormula ots
      if !isTerm m then none
      some (some m, r3)
    | _ => some (none, r2)
  -- (without an object, the clause ends, or the sentence goes on: `$x$ VERBs and …`)
  let goesOn : Bool := match r3 with
    | .w w :: _ => [w!"and", w!"or", w!"if", w!"iff", w!"whenever", w!"but"].contains w
    | _ => false
  if o.isNone && !clauseEnd r3 && !goesOn then none
  -- (a second object, at the end of the clause: `$x$ VERBs $y$ and $z$`)
  -- (after `not`, `or`: `$x$ does not VERB $y$ or $z$`, neither of them)
  let (o2, r3) : Option MT × List Chunk := match o, r3 with
    | some _, .w a :: .m ts3 :: r4 =>
      if a != (if neg then w!"or" else w!"and") || !clauseEnd r4 then (none, r3) else
      match readFormula ts3 with
      | some m => if isTerm m then (some m, r4) else (none, r3)
      | none => (none, r3)
    | _, _ => (none, r3)
  -- (`$x$ and $y$ do not VERB $z$`, `$x$ does not VERB $y$ and $z$`: not both, or neither;
  -- the sentence does not say which. `… $y$ or $z$` after `not` is neither)
  if neg && s2.isSome then none
  if neg && o2.isNone && (match o, r3 with
      | some _, .w a :: .m _ :: r4 => a == w!"and" && clauseEnd r4
      | _, _ => false) then none
  let subjects := [s] ++ s2.toList
  let objects : List (Option MT) := [o] ++ (o2.map some).toList
  match subjects.flatMap fun x => objects.map fun y => Clause.verb x ws y neg base with
  | [c] => some (c, r3)
  | cls => some (.both cls, r3)

/-- `Neither $x$ nor $y$ VERBs [$z$]`: the verb of neither. -/
def neitherVerb (cs : List Chunk) : Option (Clause × List Chunk) := do
  let .w n :: .m xs :: .w o :: .m ys :: r := cs | none
  if n != w!"neither" || o != w!"nor" then none
  let x ← readFormula xs
  let y ← readFormula ys
  let isTerm (m : MT) : Bool := match m with
    | .chain _ _ | .quant _ _ _ _ | .limp _ _ => false
    | _ => true
  if !isTerm x || !isTerm y then none
  let (ws, r2) ← verbWords r
  let (ob, r3) : Option MT × List Chunk ← match r2 with
    | .m ots :: r3 => do
      let m ← readFormula ots
      if !isTerm m then none
      some (some m, r3)
    | _ => some (none, r2)
  if !clauseEnd r3 then none
  some (.both [.verb x ws ob true false, .verb y ws ob true false], r3)

/-- The words after `is` in `$x$ is VERBed by every NP`, `$x$ is VERBed by some NP`, `$x$ is
not VERBed by any NP`, `$x$ is VERBed by no NP`: the verb of the objects of the noun phrase,
with `$x$` after it. The words of the clause are the form of the verb after `is`, marked
`@by` (`$y$ is VERBed by $x$` with a formula is the modifier of the verb). `not` before
`every` or `a` says not which of two readings is meant, and is not read. -/
def passiveOf (s : MT) (neg : Bool) (r : List Chunk) : Option (Clause × List Chunk) := do
  let ws : List Codes := (r.takeWhile fun c => match c with | .w w => w != w!"by" | _ => false).filterMap fun c =>
    match c with | .w w => some w | _ => none
  if ws.isEmpty || ws.length > 3 || ws.any verbStops.contains then none
  let .w b :: .w q :: r2 := r.drop ws.length | none
  if b != w!"by" then none
  let noneOf := (neg && q == w!"any") || (!neg && q == w!"no")
  let univ := q == w!"every" || q == w!"each" || noneOf
  if !univ && ![w!"some", w!"a", w!"an"].contains q then none
  if neg && !noneOf then none
  let ends := [w!"and", w!"or", w!"if", w!"iff", w!"then", w!"when", w!"whenever", w!"since", w!"because", w!"so",
    w!"hence", w!"thus", w!"but", w!"while", w!"whereas", w!"is", w!"are", w!"has", w!"have", w!"does", w!"do",
    w!"not", w!"where", w!"unless", w!"provided", w!"that", w!"which"]
  let npc := r2.takeWhile fun c => match c with
    | .w w => !ends.contains w
    | .m _ | .p 45 => true
    | _ => false
  let (np, x) ← npWithLetter w!"\\verbobj" npc
  let inner : Clause := .verb (.id x) ([w!"@by"] ++ ws) (some s) noneOf false
  some (if univ then .forEveryNP inner np else .existsNP np false (some inner), r2.drop npc.length)

/-- `verbClauseWith`, the clause after `that` in its object a verb with a formula or nothing
after it (`$a$ VERBs every NP that VERBs $y$`). -/
def verbClause (cs : List Chunk) : Option (Clause × List Chunk) :=
  verbClauseWith (fun rc => match verbClauseWith (fun _ => none) rc with
    | some (c, r) => if isEnd r then some c else none
    | none => none) cs

/-- `every NP VERBs …`, `each …`, `some NP VERBs …`, `no NP VERBs …`, `not every NP VERBs
…`, where no form of a clause reads the words: the clause of a verb that the article
defines, if it defines one of the words. The clause runs to a comma, to the end, or to a
word that goes on with the sentence (`and` before a formula at the end of the clause is a
second object). Not with a verb that the forms of a clause read themselves, outside a
clause after `that`. -/
def npVerbClause (cs : List Chunk) : Option (Clause × List Chunk) := do
  let quant : Option (Codes × List Chunk) := match cs with
    | .w n :: .w e :: r =>
      if n == w!"not" && e == w!"every" then some (w!"notevery", r)
      else if [w!"every", w!"each"].contains n then some (w!"every", .w e :: r)
      else if n == w!"some" || n == w!"no" then some (n, .w e :: r)
      else none
    | _ => none
  let (q, r) ← quant
  let stops := [w!"if", w!"then", w!"iff", w!"whenever", w!"since", w!"because", w!"so", w!"hence", w!"thus", w!"but",
    w!"where", w!"unless", w!"provided"]
  let rec run : Nat → List Chunk → List Chunk → List Chunk
    | 0, _, acc => acc.reverse
    | f + 1, cs, acc => match cs with
      | .w w :: rest =>
        if stops.contains w then acc.reverse
        else if w == w!"and" || w == w!"or" then
          (match rest with
            | .m t :: more => if clauseEnd more then run f more (.m t :: .w w :: acc) else acc.reverse
            | _ => acc.reverse)
        else run f rest (.w w :: acc)
      | .m t :: rest => run f rest (.m t :: acc)
      | .p 45 :: rest => run f rest (.p 45 :: acc)
      | _ => acc.reverse
  let body := run (r.length + 1) r []
  let core := [w!"is", w!"are", w!"was", w!"were", w!"has", w!"have", w!"satisfies", w!"satisfy", w!"exists",
    w!"exist", w!"converges", w!"diverges", w!"there", w!"contains", w!"contain", w!"divides", w!"divide", w!"lies",
    w!"lie", w!"belongs", w!"belong", w!"equals", w!"equal", w!"exceeds", w!"exceed", w!"attains", w!"attain",
    w!"admits", w!"admit", w!"vanishes", w!"vanish"]
  -- (a verb that the grammar reads itself is no part of the clause, except after `that`)
  let coreAt (i : Nat) : Bool := match body[i]?, (if i == 0 then none else body[i - 1]?) with
    | some (.w w), prev => core.contains w && !(match prev with | some (.w t) => t == w!"that" || t == w!"which" | _ => false)
    | _, _ => false
  if (List.range body.length).any coreAt then none
  let words := body.filter fun c => match c with | .w _ => true | _ => false
  if words.length < 2 then none
  some (.npVerb q body, r.drop body.length)

/-- The standard adjectives of a clause alone, unless the vocabulary's reading of the
whole list (`$S$ is compact and perfect`, `compact` a standard adjective and `perfect`
one of a field) reads further. And where the clause is a formula alone that words follow
which no form of a clause reads (`$x$ dominates $y$`): a verb, for the article to define. -/
def clause2Core (cs : List Chunk) : Option (Clause × List Chunk) :=
  match clause1 cs with
  | some (.adjectives m adjs, r2) =>
    if moreWords r2 then
      match clause1 cs true with
      | some (c', r') => if r'.length < r2.length then some (c', r') else some (.adjectives m adjs, r2)
      | none => some (.adjectives m adjs, r2)
    else some (.adjectives m adjs, r2)
  | some (.scoped f [] none none, r2) =>
    if r2.length + 1 == cs.length then (verbClause cs).orElse fun _ => some (.scoped f [] none none, r2)
    else some (.scoped f [] none none, r2)
  | none => (npVerbClause cs).orElse fun _ => neitherVerb cs
  | r => r

/-- The verbs that go on with the subject of the clause before them (`$G$ is connected and has no cycle`). -/
def furtherVerbs : List Codes := [w!"is", w!"has", w!"contains", w!"divides", w!"lies", w!"belongs", w!"converges", w!"diverges",
  w!"satisfies", w!"equals", w!"does"]

/-- `the integer $x$ is positive`: what the words before a formula and its verb say of it (`nounClause`), and the clause from the formula on. The formula is a letter
with its indices, or any value of an integer (`the integer $2k$ is even`) or of the operator that the words name (`the determinant $\det A$`). The names of operations
and values (`the sum $a+b$`, `the length $x$`) are left to the other wordings of the sentence. -/
def nounSubject (cs : List Chunk) : Option (List Clause × List Chunk) := do
  let stops := [w!"that", w!"which", w!"such", w!"whose", w!"than", w!"only", w!"same", w!"other", w!"following", w!"be", w!"has", w!"have", w!"contains",
    w!"satisfies", w!"lies", w!"belongs", w!"does", w!"over", w!"under", w!"into", w!"onto"]
  let r ← kw [w!"the"] cs
  let ws := r.takeWhile fun (c : Chunk) => match c with
    | .w w => !notionStops.contains w && !stops.contains w
    | .p 45 => true
    | _ => false
  let names := ws.filterMap fun (c : Chunk) => match c with | .w w => some (lower w) | _ => none
  if names.isEmpty || names.length > 4 || (operationNoun names).isSome || (match names with | [w] => valueNouns.contains w | _ => false) then none
  let rest := r.drop ws.length
  let (ts, r1) ← mathChunk rest
  let m ← readFormula ts
  let said := nounClause ws m (saysOfValue r1)
  let integer : Bool := match ws with | [.w w] => w == w!"integer" | _ => false
  let fits : Bool := match m with
    | .id _ | .sub (.id _) _ | .sup (.id _) _ => true
    | .chain _ (_ :: _) | .conj _ => false
    | _ => integer || said.isEmpty
  if !fits then none
  let v ← r1.head?
  if !(match v with
      | .w w => [w!"is", w!"are", w!"has", w!"have", w!"contains", w!"satisfies", w!"admits", w!"lies", w!"belongs", w!"does", w!"equals", w!"exceeds",
          w!"divides", w!"converges", w!"diverges"].contains w
      | _ => false) then none
  some (said, rest)

/-- `clause2Core`, or the clause of a formula with a noun before it (`nounSubject`). -/
def clause2 (cs : List Chunk) : Option (Clause × List Chunk) :=
  (clause2Core cs).orElse fun _ => do
    let (said, r) ← nounSubject cs
    let (c, r') ← clause2Core r
    some (withNouns said c, r')

/-- `$G$ is connected and has no cycle`: after a clause about a formula, `and` and a verb go on
with the same subject (`$G$ is connected and $G$ has no cycle`), both. -/
def ellipticMore (cs : List Chunk) (res : Clause × List Chunk) : Clause × List Chunk :=
  match cs, res.2 with
  | .m s :: .w _ :: _, .w a :: r@(.w v :: _) =>
    if a == w!"and" && furtherVerbs.contains v then
      match clause2Core (.m s :: r) with
      | some (c2, r2) => (.both [res.1, c2], r2)
      | none => res
    else res
  | _, _ => res

/-- `clause2Core`, and `$G$ is finite and has order $4$` (where the words after `is` would swallow
`and has …`): the clause before `and`, then the same subject with the verb after it. -/
def clause2E0 (cs : List Chunk) : Option (Clause × List Chunk) :=
  let split : Option (Clause × List Chunk) := do
    let .m _ :: .w _ :: _ := cs | none
    let i ← (List.range cs.length).find? fun i => match (cs[i]? : Option Chunk), (cs[i + 1]? : Option Chunk) with
      | some (.w a), some (.w v) => a == w!"and" && furtherVerbs.contains v
      | _, _ => false
    if i == 0 then none
    -- (not inside `if and only if`)
    if (cs.take i).any (fun c => match c with | .w w => w == w!"if" || w == w!"iff" || w == w!"or" | _ => false) then none
    let (p, r) ← clause2Core (cs.take i ++ [.p 46])
    if !(match r with | [] | [.p 46] => true | _ => false) then none
    let res := ellipticMore cs (p, cs.drop i)
    if res.2.length == (cs.drop i).length then none
    some res
  split <|> (clause2Core cs).map (ellipticMore cs)

/-- `clause2E0`, or the clause of a formula with a noun before it (`nounSubject`): also where the reading with the noun ends before `and` and a second verb (`the
integer $x$ is at least $1$ and is odd`). -/
def clause2E (cs : List Chunk) : Option (Clause × List Chunk) :=
  let noun : Option (Clause × List Chunk) := do
    let (said, r) ← nounSubject cs
    let (c, r') ← clause2E0 r
    some (withNouns said c, r')
  match clause2E0 cs with
  | some (c, r) =>
    let more : Bool := match r with
      | .w a :: .w v :: _ => a == w!"and" && furtherVerbs.contains v
      | _ => false
    if more then noun.orElse fun _ => some (c, r) else some (c, r)
  | none => noun

/-- A clause, or two of them joined by `if and only if` or by `or`
(`$S$ is compact if and only if $S$ is closed and bounded`, `$G$ is cyclic or $G$ is
isomorphic to $V$`). -/
def clause0 (cs : List Chunk) : Option (Clause × List Chunk) :=
  let iffW := [w!"if", w!"and", w!"only", w!"if"]
  -- the two clauses around the first `if and only if` (or `or`), each read whole
  let splitAt (ws : List Codes) (mk : Clause → Clause → Clause) : Option (Clause × List Chunk) := do
    let i ← (List.range cs.length).find? fun i => (kw ws (cs.drop i)).isSome
    if i == 0 then none
    -- (the first clause as a sentence of its own, with its full stop)
    let (p, r) ← clause2 (cs.take i ++ [.p 46])
    if !(match r with | [] | [.p 46] => true | _ => false) then none
    -- (`Equality holds if and only if $x=0$ or $x=1$.`: the condition does not end before `or`)
    if (match p with | .equalityWhen _ | .equalityOn _ => ws == [w!"or"] | _ => false) then none
    let rest := cs.drop (i + ws.length)
    -- (`An ideal $M$ of $R$ is prime if and only if $R/M$ is …`: the variable of the objects of
    -- the first clause, which the second uses, is bound over both, not in the first alone)
    let ownVar (np : List Chunk) : Option Codes :=
      let k := np.findIdx (fun c => match c with | .w _ | .p 45 => false | _ => true)
      match np[k]?, (if k == 0 then none else np[k - 1]?) with
      | some (.m [.id v]), some (.w w) =>
        if [w!"of", w!"in", w!"on", w!"over", w!"to", w!"from", w!"with", w!"at", w!"by", w!"for", w!"modulo"].contains w then none else some v
      | _, _ => none
    let usedAfter : Bool := match p with
      | .everyIs np _ _ | .everyMod np _ => match ownVar np with
        | some v => rest.any fun c => match c with | .m ts => ts.contains (.id v) | _ => false
        | none => false
      | _ => false
    if usedAfter then none
    let (q, r2) ← clause2E rest
    -- (`A or B or C`: each further `or`, one of them)
    let rec more : Nat → Clause → List Chunk → Clause × List Chunk
      | 0, q, r => (q, r)
      | g + 1, q, r =>
        if ws != [w!"or"] then (q, r) else
        match kw [w!"or"] r >>= clause2E with
        | some (q', r') => more g (Clause.orC q q') r'
        | none => (q, r)
    let (q, r2) := more 6 q r2
    -- (`… if and only if $G$ is connected and $G$ has no cycle`: `and` and `or` without a comma
    -- join clauses inside the second side; a clause after them is no claim of its own, and
    -- what they cannot join leaves the sentence unread)
    let rec side : Nat → Option Bool → Clause → List Chunk → Option (Clause × List Chunk)
      | 0, _, q, r => some (q, r)
      | g + 1, kind, q, r =>
        if ws != iffW then some (q, r) else
        -- (another equivalence follows, `… and $C$ if and only if $D$`: a claim of its own)
        let upTo := r.takeWhile fun (c : Chunk) => match c with | .p 44 | .p 46 | .p 59 => false | _ => true
        if (List.range upTo.length).any (fun i => (kw iffW (upTo.drop i)).isSome) then some (q, r) else
        match kw [w!"and"] r, kw [w!"or"] r with
        | some r', _ =>
          if kind == some false then none else
          (clause2E r').bind fun (q', r'') => side g (some true) (match q with
            | .both qs => Clause.both (qs ++ [q'])
            | q => Clause.both [q, q']) r''
        | none, some r' =>
          if kind == some true then none else
          (clause2E r').bind fun (q', r'') => side g (some false) (Clause.orC q q') r''
        | none, none => some (q, r)
    let (q, r2) ← side 6 none q r2
    -- (`$f$ is continuous if and only if $f^{-1}(V)$ is open for every open subset $V$ of $Y$`:
    -- an object that the words after the second clause bind is bound in that clause alone,
    -- unless the first clause names it too, `$a+x\le b+x$ if and only if $a\le b$ for every
    -- real number $x$`)
    let named (v : Codes) : Bool := (cs.take i).any fun c => match c with
      | .m ts | .d ts _ => ts.contains (.id v)
      | _ => false
    let vs := trailingVars r2
    -- (`… if and only if $f(0)=2$ and $f(i)=1$ for every integer $i$ with $2\le i\le n$`: the
    -- phrase binds the last clauses of the second side that name its object, not a clause
    -- before them that does not, as after a clause of its own)
    let rec splitAnd : List Chunk → List Chunk → List (List Chunk)
      | [], acc => [acc.reverse]
      | c :: cs', acc => match c with
        | .w w => if w == w!"and" then acc.reverse :: splitAnd cs' [] else splitAnd cs' (c :: acc)
        | _ => splitAnd cs' (c :: acc)
    let conjs : List (List Chunk) := splitAnd (rest.take (rest.length - r2.length)) []
    let namesV (cs' : List Chunk) : Bool := cs'.any fun c => match c with
      | .m ts | .d ts _ => vs.any fun v => ts.contains (.id v)
      | _ => false
    let k := conjs.length - (conjs.reverse.takeWhile namesV).length
    let (q, r2) := if vs.isEmpty || vs.any named then (q, r2) else
      match q with
      | .both qs =>
        if qs.length == conjs.length && 0 < k && k < qs.length then
          let (q2, r3) := everyNPAfter (match qs.drop k with | [q1] => q1 | qs' => .both qs') r2
          (Clause.both (qs.take k ++ [q2]), r3)
        else everyNPAfter q r2
      | _ => everyNPAfter q r2
    -- (`$x\le y$ or $y\le x$ for all $x,y\in A$`: the binder that the last formula ends with
    -- binds a letter of the first side too, so it is the binder of both)
    match lastScope 8 q with
    | some (bvs, d, q') => if bvs.any named then some (Clause.under (.every bvs d) (mk p q'), r2) else some (mk p q, r2)
    | none => some (mk p q, r2)
  let split : Option (Clause × List Chunk) := splitAt iffW .iffC <|> splitAt [w!"or"] .orC
  let hasWord (np : List Chunk) (w : Codes) : Bool := np.any fun c => match c with | .w v => v == w | _ => false
  -- (`$x$ is open in $X$ and the preimage of $U$ is open in $X$`: the clause before `and`, where
  -- the words after it have a subject and a verb of their own)
  let beforeAnd : Option (Clause × List Chunk) := do
    let i ← (List.range cs.length).find? fun i => match (cs[i]? : Option Chunk), (cs[i + 1]? : Option Chunk) with
      | some (.w a), some (.w t) => a == w!"and" && ([w!"the", w!"every", w!"each", w!"all", w!"there"].contains t ||
          (t == w!"for" && (match (cs[i + 2]? : Option Chunk) with | some (.w q) => [w!"every", w!"each", w!"all", w!"any"].contains q | _ => false)))
      | _, _ => false
    if i == 0 then none
    -- (`… and there is|exists …`, `… and every $y\in A$ satisfies …`, `… and for every $y\in A$ …`: a clause of its own)
    let there := match (cs[i + 1]? : Option Chunk) with | some (.w t) => [w!"there", w!"every", w!"each", w!"for"].contains t | _ => false
    if !there && !((cs.drop (i + 2)).any fun c => match c with | .w v => v == w!"is" || v == w!"are" | _ => false) then none
    let (p, r) ← clause2 (cs.take i ++ [.p 46])
    if !(match r with | [] | [.p 46] => true | _ => false) then none
    some (p, cs.drop i)
  match clause2E cs with
  | some (c, r) =>
    -- (a noun phrase that has swallowed `and` and a clause with its own verb)
    let andQuant (ws : List Codes) : Bool := (ws.zip (ws.drop 1)).any fun (a, t) => a == w!"and" && [w!"every", w!"each", w!"for", w!"there"].contains t
    let swallowedAnd : Bool := match c with
      | .isA _ np _ => hasWord np w!"and" && (hasWord np w!"is" || hasWord np w!"are" || hasWord np w!"there" ||
          andQuant (np.map fun c => match c with | .w w => w | _ => []))
      | .pred _ ws _ | .firstOf (.pred _ ws _) _ => andQuant ws
      | _ => false
    let andRes := if swallowedAnd then beforeAnd else none
    if andRes.isSome then andRes else
    -- (a clause that stops before the connective, or a noun phrase that has swallowed it)
    let swallowed := match c with
      | .isA _ np _ => hasWord np w!"or" || (hasWord np w!"only" && hasWord np w!"if")
      -- (`$G$ is Eulerian if and only if every vertex of $G$ …` read as `is WORDS of $G$`)
      | .pred _ ws _ | .firstOf (.pred _ ws _) _ => ws.contains w!"or" || (ws.contains w!"only" && ws.contains w!"if")
      | _ => false
    if (kw iffW r).isSome || (kw [w!"or"] r).isSome || swallowed then split <|> some (c, r) else some (c, r)
  | none => split

/-- `Exactly one of $a<b$, $a=b$ and $a>b$ holds.`, `Exactly one of $n$ and $n+1$ is even.`,
`At least one of …`, `At most one of …`, `Each of $a$, $b$ and $c$ is positive.`, `Neither of $x$
and $y$ is zero.`, `None of …`: the clause of each of the formulas (a statement that holds,
is true or is satisfied; or what the words after them say of each), and how many of them hold. -/
def countedOf (cs : List Chunk) : Option (Clause × List Chunk) := do
  -- 0 exactly one, 1 at least one, 2 at most one, 3 each, 4 none
  let (mode, r) ← (kw [w!"exactly", w!"one", w!"of"] cs).map (0, ·) <|> (kw [w!"at", w!"least", w!"one", w!"of"] cs).map (1, ·) <|>
    (kw [w!"at", w!"most", w!"one", w!"of"] cs).map (2, ·) <|> (kw [w!"each", w!"of"] cs).map (3, ·) <|>
    (kw [w!"neither", w!"of"] cs).map (4, ·) <|> (kw [w!"none", w!"of"] cs).map (4, ·)
  -- (`of the integers $n$ and $n+1$`: the words before the formulas say what each of them is; not `of the statements $a<b$ and $b<a$`)
  let (names, r) : List Chunk × List Chunk := match kw [w!"the"] r with
    | some r1 =>
      let ws := r1.takeWhile fun c => match c with | .w _ => true | _ => false
      let stated : Bool := match ws.getLast? with
        | some (.w w) => [w!"statements", w!"conditions", w!"inequalities", w!"equations", w!"relations", w!"properties", w!"assertions", w!"identities",
            w!"formulas", w!"claims", w!"cases", w!"alternatives", w!"equalities", w!"inclusions", w!"assumptions", w!"possibilities"].contains w
        | _ => false
      if ws.length ≤ 2 && (match r1.drop ws.length with | .m _ :: _ => true | _ => false) then (if stated then [] else ws, r1.drop ws.length) else ([], r)
    | none => ([], r)
  -- the formulas: separated by commas, `and`, `or`
  let rec items : Nat → List Chunk → List (List MTok) → Option (List (List MTok) × List Chunk)
    | 0, _, _ => none
    | f + 1, cs, acc =>
      match cs with
      | .m ts :: r =>
        let acc := ts :: acc
        let sep := ((punct 44 r).map fun r1 => (kw [w!"and"] r1 <|> kw [w!"or"] r1).getD r1) <|> kw [w!"and"] r <|> kw [w!"or"] r
        match sep with
        | some r1 => match r1 with
          | .m _ :: _ => items f r1 acc
          | _ => none
        | none => some (acc.reverse, r)
      | _ => none
  let (fs, r1) ← items (r.length + 1) r []
  if fs.length < 2 then none
  -- `neither of $x$ and $y$`: two of them
  if mode == 4 && (kw [w!"neither", w!"of"] cs).isSome && fs.length != 2 then none
  -- what is said of each
  -- (`$φ$ holds` is read as `$φ$` before the grammar: the formulas at the end of the clause)
  let holds := (kw [w!"holds"] r1 <|> kw [w!"is", w!"true"] r1 <|> kw [w!"is", w!"satisfied"] r1 <|> kw [w!"is", w!"valid"] r1 <|>
    (if clauseEnd r1 then some r1 else none))
  let cls ← match holds with
    | some rest => fs.mapM fun f => do
      let (c, r') ← clause2 [.m f, .p 46]
      if !isEnd r' then none
      some (c, rest)
    | none => do
      let _ ← kw [w!"is"] r1 <|> kw [w!"has"] r1 <|> kw [w!"divides"] r1 <|> kw [w!"lies"] r1 <|> kw [w!"belongs"] r1
      fs.mapM fun f => clause2 ([.m f] ++ r1)
  let rest := (cls.head?.map (·.2)).getD []
  -- (each of them read to the same end)
  if !(cls.all fun (_, r') => r'.length == rest.length) then none
  -- (`each of $a$ and $b$ is less than $k$ for some integer $k$`: such a `k` for each of them, and not one for both. Not `exactly one of $n$ and $n+1$
  -- is even for every integer $n$`, where the range is one of the subject)
  let ofSubject : Bool := (trailingVars rest).any fun v => fs.any fun f => f.any fun t => match t with | .id n => n == v | _ => false
  let some_ : Bool := (kw [w!"for", w!"some"] rest).isSome
  let every_ : Bool := [w!"every", w!"all", w!"each"].any fun q => (kw [w!"for", q] rest).isSome
  if !ofSubject && (match mode with
    | 1 => !some_ && (every_ || saysThereIs rest)
    | 3 => saysThereIs rest
    | _ => every_ || saysThereIs rest) then none
  let cs' := cls.map (·.1)
  let others (i : Nat) : List Clause := cs'.zipIdx.filterMap fun (d, j) => if j == i then none else some (Clause.noneExist d)
  let result : Clause := match mode with
    | 0 =>
      let alts := cs'.zipIdx.map fun (c, i) => Clause.both (c :: others i)
      match alts with
      | a :: more => more.foldl (fun acc b => Clause.orC acc b) a
      | [] => .absurd
    | 1 => match cs' with
      | a :: more => more.foldl (fun acc b => Clause.orC acc b) a
      | [] => .absurd
    | 2 =>
      let pairs := cs'.zipIdx.flatMap fun (c, i) => (cs'.drop (i + 1)).map fun d => Clause.noneExist (.both [c, d])
      .both pairs
    | 3 => .both cs'
    | _ => .both (cs'.map Clause.noneExist)
  let ns := fs.flatMap fun f => match readFormula f with
    | some (.chain _ (_ :: _)) | none => []
    | some m => nounClause names m true
  some (withNouns ns result, rest)

/-- A clause: one about several formulas and how many of them hold (`countedOf`), or `clause0`. -/
def clause (cs : List Chunk) : Option (Clause × List Chunk) :=
  countedOf cs <|> clause0 cs

/-- The first of the phrases that the chunks begin with: the rest. -/
def anyKw (ps : List (List Codes)) (cs : List Chunk) : Option (List Chunk) :=
  ps.findSome? fun p => kw p cs

/-- The words that announce a list of statements: `the following hold`, `the following
statements are true`, `we have the following`. -/
def announceWords : List (List Codes) :=
  [[w!"the", w!"following", w!"hold"], [w!"the", w!"following", w!"holds"],
   [w!"the", w!"following", w!"statements", w!"hold"], [w!"the", w!"following", w!"assertions", w!"hold"],
   [w!"the", w!"following", w!"claims", w!"hold"], [w!"the", w!"following", w!"properties", w!"hold"],
   [w!"the", w!"following", w!"are", w!"true"], [w!"the", w!"following", w!"is", w!"true"],
   [w!"the", w!"following", w!"statements", w!"are", w!"true"],
   [w!"the", w!"following", w!"assertions", w!"are", w!"true"],
   [w!"we", w!"have", w!"the", w!"following"]]

/-- The words of a link between two statements. -/
def linkWords : List (List Codes) :=
  [[w!"if", w!"and", w!"only", w!"if"], [w!"iff"], [w!"only", w!"if"], [w!"only", w!"when"], [w!"exactly", w!"when"], [w!"exactly", w!"if"],
   [w!"precisely", w!"when"], [w!"precisely", w!"if"], [w!"when", w!"and", w!"only", w!"when"], [w!"implies"], [w!"imply"]]

/-- Whether there is a link in the chunks. -/
def hasLink (cs : List Chunk) : Bool := (List.range cs.length).any fun i => (anyKw linkWords (cs.drop i)).isSome

/-- Whether the chunks speak of an object: with one of its letters `vs`, unless they bind the letter themselves (`every $x\in B$ is …`), or with
`it` or `its`. -/
def speaksOf (vs : List MTok) (r : List Chunk) : Bool := go false r
where
  go : Bool → List Chunk → Bool
    | _, [] => false
    | q, c :: rest => match c with
      | .w w =>
        if [w!"it", w!"its", w!"they", w!"their", w!"them"].contains w then true else
        go (q || [w!"every", w!"each", w!"any", w!"all", w!"some", w!"no", w!"there"].contains w) rest
      | .m ts | .d ts _ =>
        if vs.any ts.contains then !(q && (ts.head?.map vs.contains).getD false) else go false rest
      | _ => go q rest

/-- `every divisor of $a$ is even if and only if $a>1$`: a statement about all the objects of a noun phrase before a link, where nothing after the
link speaks of such an object. The link joins the whole statement to what follows, and the quantifier may not be put in front of the sentence (`for every
divisor $x$ of $a$, $x$ is even if and only if $a>1$`). `Leanify/Compose.lean` reads such a sentence. After `no` and `not every` the same is true
of a condition (`no divisor of $a$ is even if $a=3$`). A noun phrase with `a` or `an` is left: it is not clear there which of the two is meant. -/
def subjectBeforeLink (cs : List Chunk) : Bool :=
  let starts (j : Nat) : Bool := j == 0 || (match (cs[j - 1]? : Option Chunk) with
    | some (.p 44) => true
    | some (.w w) => w == w!"then" || w == w!"that"
    | _ => false)
  (List.range cs.length).any fun j => starts j && (match cs.drop j with
    | .w q :: np =>
      let q := lower q
      let neg := [w!"no", w!"not", w!"none", w!"neither"].contains q
      if !(neg || [w!"every", w!"each", w!"any", w!"all", w!"both"].contains q || (j == 0 && (q == w!"a" || q == w!"an"))) then false else
      let links := if neg then linkWords ++ [[w!"if"], [w!"when"], [w!"whenever"], [w!"unless"], [w!"provided"]] else linkWords
      match (List.range np.length).find? fun i => (anyKw links (np.drop i)).isSome with
      | some i => !speaksOf (if q == w!"both" || q == w!"neither" then [] else npLetters (np.take i)) (np.drop i)
      | none => false
    | _ => false)

/-- `Every NP $x$ is …` as `For every NP $x$, $x$ is …` (`Every cyclic group $G$ is
abelian.`): the noun phrase ends with its variable. -/
def everyIsSent (cs : List Chunk) : Option (List Chunk) := do
  let r ← kw [w!"every"] cs
  let (np, r1) ← chunksUntilV [w!"is"] r []
  let _ ← kw [w!"is"] r1
  -- (the variable: the first formula, after the noun; a modifier may follow it, `every point
  -- $P$ lying on $\Gamma$ is …`)
  -- (a formula after a preposition is a complement, `every subgroup of $G$ is normal`: the
  -- object has a variable of its own)
  let preps := [w!"of", w!"in", w!"on", w!"over", w!"to", w!"from", w!"with", w!"at", w!"by", w!"for"]
  -- (a formula before a hyphen is part of an adjective, `every $\tau$-open subset of $X$`: it
  -- is not the variable of the noun phrase, and the phrase may begin with it)
  let formulaAt (i : Nat) : Bool := (match np[i]? with | some (.m _) => true | _ => false) &&
    !(match np[i + 1]? with | some (.p 45) => true | _ => false)
  let firstFormula : Option Nat := (List.range np.length).find? formulaAt
  let firstAfterPrep : Bool := match firstFormula with
    | some (i + 1) => match np[i]? with
      -- (also after a word that takes an object, `every open set containing $x$`)
      | some (.w w) => objectWord w
      | _ => false
    | _ => false
  let wordHead : Bool := match np with
    | .w _ :: _ | .m _ :: .p 45 :: .w _ :: _ => true
    | _ => false
  let adjFormula : Bool := (List.range np.length).any fun i =>
    (match np[i]? with | some (.m _) => true | _ => false) && !formulaAt i
  -- (`every divisor of an integer $n$ is …`: the letter is that of the integer, and what is said is said of the divisor)
  if wordHead && firstFormula.any (insideArticle np) then
    return [.w w!"for", .w w!"every"] ++ withVarAt np w!"ve" ++ [.p 44, .m [.id w!"ve"]] ++ r1
  if firstAfterPrep && wordHead then
    let v : Codes := w!"ve"
    -- (with a formula after the complement, `every subgroup of $G$ of order $p$`, the variable
    -- follows the noun's words: `subgroup $x$ of $G$ of order $p$`)
    let rec headLen : Nat → List Chunk → Nat
      | 0, _ => 0
      | f + 1, cs => match cs with
        | .w w :: r => if preps.contains w || [w!"that", w!"which", w!"such", w!"whose"].contains w then 0 else headLen f r + 1
        | .p 45 :: r => headLen f r + 1
        | .m _ :: .p 45 :: r => headLen f r + 2
        | _ => 0
    let k := headLen (np.length + 1) np
    let afterComp := (np.drop k).drop 2
    if afterComp.any (fun c => match c with | .m _ => true | _ => false) then
      return [.w w!"for", .w w!"every"] ++ np.take k ++ [.m [.id v]] ++ np.drop k ++ [.p 44, .m [.id v]] ++ r1
    return [.w w!"for", .w w!"every"] ++ withVarAt np v ++ [.p 44, .m [.id v]] ++ r1
  match firstFormula.bind (np[·]?) with
  | some (.m [.id v]) => some ([.w w!"for", .w w!"every"] ++ np ++ [.p 44, .m [.id v]] ++ r1)
  | some (.m [.cmd v]) => some ([.w w!"for", .w w!"every"] ++ np ++ [.p 44, .m [.cmd v]] ++ r1)
  -- (`every integer $n\ge2$ is …`: the variable of the condition)
  | some (.m ts) =>
    match readFormula ts with
    | some (.chain (.id v) (_ :: _)) => some ([.w w!"for", .w w!"every"] ++ np ++ [.p 44, .m [.id v]] ++ r1)
    | _ =>
      -- (`every prime $p\equiv1\pmod4$ is …`: the variable of the congruence)
      match ts with
      | .id v :: .cmd e :: _ => if e == w!"equiv" then some ([.w w!"for", .w w!"every"] ++ np ++ [.p 44, .m [.id v]] ++ r1) else none
      | _ =>
        -- (`every integer greater than $1$ is …`: a bound after a comparison, the object has a
        -- variable of its own)
        let afterThan := match np.findIdx? (fun c => match c with | .m _ => true | _ => false) with
          | some (i + 1) => match np[i]? with | some (.w w) => w == w!"than" | _ => false
          | _ => false
        if !afterThan then none else
        let v : Codes := w!"ve"
        some ([.w w!"for", .w w!"every"] ++ withVarAt np v ++ [.p 44, .m [.id v]] ++ r1)
  | some _ => none
  | none =>
    -- `Every Harshad number is a positive integer.`: a noun after `is a`, of an object
    -- that the sentence does not name (a variable of its own)
    let r2 ← kw [w!"is"] r1
    -- (or an adjective with a formula, `is $2$-colorable`; or any predicate of a noun phrase
    -- with a relative clause, `every integer that is not prime is …`)
    let relative := match (withVarAt np w!"ve").getLast? with
      | some (.m [.id x]) => x != w!"ve"
      | _ => true
    -- (or a comparison, `is equal to $2$`, `is at most $n$`)
    let compares := [[w!"equal", w!"to"], [w!"less", w!"than"], [w!"greater", w!"than"], [w!"at", w!"most"],
      [w!"at", w!"least"], [w!"not", w!"equal", w!"to"], [w!"different", w!"from"], [w!"smaller", w!"than"],
      [w!"larger", w!"than"], [w!"bigger", w!"than"]]
    let _ ← kw [w!"a"] r2 <|> kw [w!"an"] r2 <|> anyKw compares r2 <|> (match r2 with
      | .m _ :: .p 45 :: .w _ :: _ => some r2
      -- (any predicate of a noun phrase with such an adjective, `every $\tau$-open set is open
      -- in $\sigma$`)
      | _ => if relative || adjFormula then some r2 else none)
    if np.isEmpty then none
    let v : Codes := w!"ve"
    some ([.w w!"for", .w w!"every"] ++ withVarAt np v ++ [.p 44, .m [.id v]] ++ r1)

/-- Whether a statement names one of the letters `own`. In `there is an $x\in B$ with $x<0$` and `every $x\in B$ is negative` the letter is one that the
statement introduces itself, and it does not name an `x` from before. -/
def namesOuter (own : List MTok) (q : List Chunk) : Bool :=
  let here : List MTok := match q with
    | .w w :: r => if ![w!"there", w!"every", w!"each", w!"all", w!"any", w!"some", w!"no", w!"for", w!"infinitely", w!"exactly"].contains w then [] else
      match r.find? fun c => match c with | .m _ | .d .. => true | _ => false with
      | some (.m ts) | some (.d ts _) => ts.takeWhile fun t => (Math.relOf t).isNone && t != .cmd w!"in"
      | _ => []
    | _ => []
  q.any fun c => match c with | .m ts | .d ts _ => own.any fun t => ts.contains t && !here.contains t | _ => false

/-- Whether the chunks after an `and` begin a statement of their own: `every $y\in B$ is …`, `there is …`, `$n$ is even`, `$n>3$`. -/
def ownStatement (r : List Chunk) : Bool := match r with
  | .w w :: _ => [w!"every", w!"each", w!"no", w!"all", w!"some", w!"there", w!"for", w!"we", w!"neither", w!"both", w!"either"].contains w
  | .m ts :: r' => (match r' with
      | .w w :: .w t :: _ => isVerbBefore w t
      | .w w :: _ => statementVerbs.contains w
      | _ => false) || (match readFormula ts with | some (.chain ..) => true | _ => false)
  | _ => false

/-- Where a statement of its own begins after `satisfies $φ$` or `with $φ$` (`cs`: from `φ` on), if one does: after a comma and `and` (`so`, `but`), and also
after an `and` alone if it is a clause in words, which is no object of these words. `every $x\in A$ satisfies $x>0$ and $B$ is not empty` says nothing of `B` for
each `x`; `satisfies $x>0$ and $n>3$` says both of it. Not a statement that names one of the objects `own`. -/
def clauseApart (own : List MTok) (cs : List Chunk) : Option Nat :=
  let names (q : List Chunk) : Bool := namesOuter own q
  let states (c : Option Chunk) : Bool := match c with
    | some (.m ts) | some (.d ts _) => (match readFormula ts with | some (.chain ..) => true | _ => false)
    | _ => false
  if own.isEmpty then none else
  (List.range cs.length).findSome? fun i => do
    let q ← if i == 0 then none else match kw [w!"and"] (cs.drop i), (cs[i - 1]? : Option Chunk) with
      | some q, _ => some q
      | none, some (.p 44) => nextWords.findSome? fun w => kw [w] (cs.drop i)
      | _, _ => none
    let q := q.takeWhile fun c => match c with | .w w => w != w!"then" | .p 46 => false | _ => true
    if !ownStatement q || names q then none
    match (cs[i - 1]? : Option Chunk) with
    | some (.p 44) =>
      -- (`satisfies $A$, $B$, and $C$`: a list; not `satisfies $A$, and $B$, and $C$`)
      let list := (List.range (i - 1)).any fun j => match (cs[j]? : Option Chunk), (cs[j + 1]? : Option Chunk) with
        | some (.p 44), some (.w w) => !nextWords.contains w
        | some (.p 44), _ => true
        | _, _ => false
      if (kw [w!"and"] (cs.drop i)).isSome && list then none else some (i - 1)
    | some (.m _) | some (.d ..) => if states q.head? then none else some i
    | _ => none

/-- `for every NP, $x$ is … and …` (`out`), cut before the `and` (`but`, `so`, a semicolon) of the first statement of its own that does not name the
object `x`: the statement about each object, and the rest from there on (nothing, if there is none). -/
def splitScope (out : List Chunk) : List Chunk × List Chunk :=
  let at_ : Option Nat := do
    let r ← kw [w!"for", w!"every"] out
    let i ← r.findIdx? fun c => match c with | .p 44 => true | _ => false
    let .m [t] ← r[i + 1]? | none
    let start := i + 4
    let j ← (List.range (out.length - start)).find? fun j => match out.drop (start + j) with
      | .p 59 :: q => ownStatement ((kw [w!"and"] q).getD q) && !namesOuter [t] q
      | .w w :: q => nextWords.contains w && ownStatement q && !namesOuter [t] q
      | _ => false
    some (start + j)
  match at_ with
  | some k => (out.take k, out.drop k)
  | none => (out, [])

/-- `Every $x\in A$ is positive and every $y\in B$ is negative.`, read as `for every $x\in A$, $x$ is positive and …` (`out`): the
statement after `and` does not name the object of the first one, so it is not about each such object. It holds where `A` is empty
too, and under the quantifier it would say nothing there. Such a sentence has two statements (`Natural.quantifiedClauseStep`), and is
none of these forms. -/
def closedScope (out : List Chunk) : Option (List Chunk) :=
  if (splitScope out).2.isEmpty then some out else none

/-- `every NP is …` as a hypothesis (`Suppose that every $\sigma$-open set is $\tau$-open`, `if
every subset of $X$ that is open in $\sigma$ is open in $\tau$, then …`), where no form of `clause`
reads it: the statement about each object of the noun phrase, as `everyIsSent` reads the
sentence `Every NP is ….` It ends before an `and` with a statement of its own (`every element of
$A$ is positive and every element of $B$ is negative`, `splitScope`). -/
def everyIsClause (cs : List Chunk) : Option (Clause × List Chunk) := do
  if subjectBeforeLink (cs.takeWhile fun c => match c with | .p 44 => false | _ => true) then none
  let out0 ← everyIsSent cs
  let (out, later) := splitScope out0
  let body := out.drop 2
  -- (`NP , $x$ is …`: the noun phrase with its variable, and the clause about it)
  let k ← (List.range body.length).find? fun i =>
    match (body[i]? : Option Chunk), (body[i + 1]? : Option Chunk), (body[i + 2]? : Option Chunk) with
    | some (.p 44), some (.m _), some (.w w) => w == w!"is"
    | _, _, _ => false
  let np := body.take k
  if np.isEmpty then none
  let (c, r) ← clause0 (body.drop (k + 1) ++ (if later.isEmpty then [] else [.p 46]))
  if later.isEmpty then some (.forEveryNP c np, r)
  else if isEnd r then some (.forEveryNP c np, later) else none

/-- `CLAUSE and CLAUSE [and CLAUSE]`, the hypothesis of `if …, then …`: each clause read on
its own (`if $f$ is continuous and $g$ is dominated by $f$, then …`). -/
def andClauses (cs : List Chunk) : Option (Clause × List Chunk) := do
  let (c, r) ← clause cs <|> everyIsClause cs
  let rec more : Nat → List Chunk → List Clause → List Clause × List Chunk
    | 0, r, acc => (acc.reverse, r)
    | f + 1, r, acc =>
      match (do let r1 ← kw [w!"and"] r; clause r1 <|> everyIsClause r1) with
      | some (c', r2) => more f r2 (c' :: acc)
      | none => (acc.reverse, r)
  let (rest, r') := more 4 r []
  some (if rest.isEmpty then c else .both (c :: rest), r')

/-- `If $A$, $B$ and $C$, then …`: after the first hypothesis `c` and its comma, further
hypotheses apart by commas, the last after `and` (or `, and`), then `, then`: all of them.
Without `then` after them the commas are no list: `If $A$, $B$ and $C$.` is the claim `B and C`
under `A`. -/
def listedHyps (c : Clause) (r : List Chunk) : Option (Clause × List Chunk) := do
  let one (r : List Chunk) : Option (Clause × List Chunk) := clause r <|> everyIsClause r
  let rec go : Nat → List Chunk → List Clause → Option (List Clause × List Chunk)
    | 0, _, _ => none
    | f + 1, r, acc => do
      match kw [w!"and"] r with
      | some r0 => let (c', r1) ← one r0; some ((c' :: acc).reverse, r1)
      | none =>
        let (c', r1) ← one r
        match kw [w!"and"] r1 with
        | some r2 => let (d, r3) ← one r2; some ((d :: c' :: acc).reverse, r3)
        | none => do
          let r2 ← punct 44 r1
          go f r2 (c' :: acc)
  let (cs, r') ← go 6 r [c]
  let r2 ← punct 44 r'
  let _ ← kw [w!"then"] r2
  some (.both cs, r')

/-- `[,] for every B, CLAUSE` after `such that`: the clause under the binders. -/
def underBinder (sub : List Chunk → Option (Clause × List Chunk)) (cs : List Chunk) :
    Option (Clause × List Chunk) := do
  let cs := optPunct 44 cs
  let (b, r) ← binder cs
  let r ← punct 44 r
  let (c, r') ← sub r
  some (.under b c, r')

/-- `with the following property.`, `such that the following holds:` before the sentence
that states the property: the chunks of that sentence. -/
def followingProperty (cs : List Chunk) : Option (List Chunk) := do
  let r ← kw [w!"with", w!"the", w!"following", w!"property"] cs <|>
    kw [w!"such", w!"that", w!"the", w!"following", w!"holds"] cs
  match r with
  | .p 46 :: r' | .p 58 :: r' => some r'
  | _ => none

/-- Whether a statement, written in the pieces `span`, has a range of its own for one of the letters `vs`: `$x>0$ for some $x\in A$`. A range behind a
later statement is not one of this statement, `$x>0$ for some $x\in A$ and $x<1$ for all $x\in A$`. -/
def rangesOver (vs : List Codes) (span : List Chunk) : Bool :=
  (List.range span.length).any fun i => (match (span[i]? : Option Chunk) with
    | some (.w w) => [w!"for", w!"every", w!"each", w!"all", w!"some", w!"any", w!"there"].contains w
    | _ => false) && (match (span.drop (i + 1)).find? fun ch => match ch with | .m _ => true | _ => false with
      | some (.m (.id v :: _)) => vs.contains v
      | some (.m (.cmd n :: _)) => vs.contains ([92] ++ n)
      | _ => false)

/-- The letters that a condition, written in the pieces `span`, introduces: `$t$` in `for every $t>s$ …`, `there is a real number $t>s$ …` and `if $t>s$, then …`. -/
def introducedIn (span : List Chunk) : List Codes :=
  let opens : List Codes := [w!"for", w!"every", w!"each", w!"all", w!"some", w!"any", w!"there", w!"no", w!"if", w!"when", w!"whenever"]
  let joins : List Codes := [w!"of", w!"in", w!"on", w!"from", w!"to", w!"by", w!"between", w!"with", w!"that", w!"which", w!"whose"]
  (List.range span.length).flatMap fun i => match (span[i]? : Option Chunk) with
    | some (.w w) =>
      if !opens.contains w then [] else
      let r := span.drop (i + 1)
      let words := r.takeWhile fun (ch : Chunk) => match ch with | .w _ => true | _ => false
      if words.any fun (ch : Chunk) => match ch with | .w w => joins.contains w | _ => false then [] else
      match (r[words.length]? : Option Chunk) with
      | some (.m ts) | some (.d ts _) =>
        (ts.takeWhile fun t => (Math.relOf t).isNone && ![.cmd w!"in", .cmd w!"colon", .sym 58].contains t).filterMap fun t => match t with
          | .id v => some v
          | .cmd n => some ([92] ++ n)
          | _ => none
      | _ => []
    | _ => []

/-- Whether one of the conditions `spans` names a letter that another one introduces, and has no range of its own for it: `such that $t>1$ for all $t>s$ and such
that $t<9$`. -/
def namesForeign (spans : List (List Chunk)) : Bool :=
  let marked := spans.map fun b => (introducedIn b, b)
  (List.range marked.length).any fun i => (List.range marked.length).any fun j => i != j && match marked[i]?, marked[j]? with
    | some (vs, _), some (own, b) => vs.any fun v => !own.contains v && b.any (chunkNames v)
    | _, _ => false

/-- The clauses after one `such that`: `CLAUSE [and CLAUSE]*`, each with the binders after it
(`for every NP`). -/
def suchThatPart (sub : List Chunk → Option (Clause × List Chunk)) (cs : List Chunk) :
    Option (Clause × List Chunk) := do
  let (c, r) ← underBinder sub cs <|> sub cs
  let (c, r) := everyNPAfter c r
  -- (each further clause with the chunks it is written in, the chunks before its separator,
  -- and that separator: `and` 0, `, and` 1, a comma alone 2: `$φ$, $ψ$ and $χ$`)
  let rec more : Nat → List Chunk → List (Clause × List Chunk × List Chunk × Nat) →
      List (Clause × List Chunk × List Chunk × Nat) × List Chunk
    | 0, r, acc => (acc.reverse, r)
    | f + 1, r, acc =>
      match (do
          let (r1, comma) ← (kw [w!"and"] r).map (·, 0) <|>
            (punct 44 r >>= kw [w!"and"]).map (·, 1) <|> (punct 44 r).map (·, 2)
          let (c', r2) ← underBinder sub r1 <|> sub r1
          let (c', r3) := everyNPAfter c' r2
          some (c', r1.take (r1.length - r3.length), r3, comma)) with
      | some (c', span, r2, comma) => more f r2 ((c', span, r, comma) :: acc)
      | none => (acc.reverse, r)
  let (rest00, r00) := more 6 r []
  -- (`, and` ends a list with commas, `$φ$, $ψ$, and $χ$`; after one clause it begins a new
  -- statement, `there is $c$ such that $φ$, and there is …`)
  let seps : List Nat := rest00.map (·.2.2.2)
  let (rest0, r0) : List (Clause × List Chunk × List Chunk × Nat) × List Chunk :=
    match (List.range seps.length).find? (fun k =>
        seps[k]? == some 1 && (k == 0 || seps[k - 1]? != some 2)) with
    | some k => (rest00.take k, (rest00[k]?.map (·.2.2.1)).getD r00)
    | none => (rest00, r00)
  -- (a list of clauses with commas ends with `and`: else the clauses end at the first comma)
  let (rest, r') : List (Clause × List Chunk) × List Chunk :=
    match rest0.getLast?, rest0.findIdx? (·.2.2.2 == 2) with
    | some (_, _, _, 2), some k =>
      ((rest0.take k).map fun x => (x.1, x.2.1), (rest0[k]?.map (·.2.2.1)).getD r0)
    | _, _ => (rest0.map fun x => (x.1, x.2.1), r0)
  -- `for every $a\in R$, $ea=a$ and $ae=a$`: a further clause about a letter of the binder
  -- that leads the clauses is under that binder too (outside it, the letter would be unbound)
  let vars : List Codes := match c with
    | .under (.every vs _) _ => vs
    | .under (.many bs) _ => bs.flatMap fun b => match b with | .every vs _ => vs | _ => []
    | _ => []
  let about (vars : List Codes) (span : List Chunk) : Bool := span.any fun ch =>
    let toks : List MTok := match ch with
      | .m ts => ts
      | .d ts _ => ts
      | _ => []
    toks.any fun t => match t with
      | .id v => vars.contains v
      | .cmd n => vars.contains ([92] ++ n)
      | _ => false
  match c with
  | .under b c0 =>
    if rest.any (fun x => about vars x.2) then some (.under b (.both (c0 :: rest.map (·.1))), r')
    else some (if rest.isEmpty then c else .both (c :: rest.map (·.1)), r')
  | _ =>
    -- `$ea=a$ and $ae=a$ for every $a\in R$`: the binder after the last clause is the binder
    -- of the clauses before it that are about its letter
    -- (not of one with a range of its own, `rangesOver`)
    let all : List (Clause × List Chunk) := (c, cs.take (cs.length - r.length)) :: rest
    match all.getLast? with
    | some (.scoped _ vs (some dom) _, _) =>
      let before := all.dropLast
      let under (x : Clause × List Chunk) : Bool := about vs x.2 && !rangesOver vs x.2
      if vs.isEmpty || before.isEmpty || !before.any under then
        some (if rest.isEmpty then c else .both (c :: rest.map (·.1)), r')
      else
        let wrapped : List Clause := before.map fun x => if under x then Clause.under (.every vs dom) x.1 else x.1
        some (.both (wrapped ++ (all.drop before.length).map (·.1)), r')
    | _ => some (if rest.isEmpty then c else .both (c :: rest.map (·.1)), r')

/-- What follows a repeated `such that`, `[,] and [also] such that`. -/
def suchThatAgain (r : List Chunk) : Option (List Chunk) :=
  ((kw [w!"and"] r) <|> (punct 44 r >>= kw [w!"and"])).bind fun r => kw [w!"such", w!"that"] ((kw [w!"also"] r).getD r)

/-- The clauses after `such that`, also after a repeated one: in `there is a real number $s$ such that $s>1$ and such that $t^2>4$ for every $t>s$`, both conditions
are said of `$s$`, and the letters of one condition are none of the other (`namesForeign`). -/
def suchThatClauses (sub : List Chunk → Option (Clause × List Chunk)) (cs : List Chunk) :
    Option (Clause × List Chunk) := do
  let (c, r) ← suchThatPart sub cs
  let rec parts : Nat → List Chunk → List (Clause × List Chunk) → Option (List (Clause × List Chunk) × List Chunk)
    | 0, _, _ => none
    | f + 1, r, acc => match suchThatAgain r with
      | none => some (acc.reverse, r)
      | some r1 => do
        let (c, r2) ← suchThatPart sub r1
        parts f r2 ((c, r1.take (r1.length - r2.length)) :: acc)
  let (rest, r') ← parts 6 r []
  if rest.isEmpty then some (c, r) else
  if namesForeign (cs.take (cs.length - r.length) :: rest.map (·.2)) then none else
  some (.both (c :: rest.map (·.1)), r')

/-- `exactly two`, `at least $2$`, `at most one`: how the number of objects is compared (0
exactly, 1 at least, 2 at most), and with which number, up to six. -/
def countPrefix (cs : List Chunk) : Option (Nat × Nat × List Chunk) := do
  let (mode, r1) ← (kw [w!"exactly"] cs <|> kw [w!"precisely"] cs).map (0, ·) <|> (kw [w!"at", w!"least"] cs).map (1, ·) <|>
    (kw [w!"at", w!"most"] cs).map (2, ·)
  match r1 with
  | .w nw :: r2 => (smallNumbers.findIdx? (· == nw)).map fun i => (mode, i + 1, r2)
  | .m kt :: r2 => match readFormula kt with
    | some (.num n) => if n == 0 || n > 6 then none else some (mode, n, r2)
    | _ => none
  | _ => none

/-- The noun phrase of counted objects: up to `such that`, to a condition `with $φ$` after its
letter, or to the end of the clause. -/
def countedNP : Nat → List Chunk → List Chunk → Option (List Chunk × List Chunk)
  | 0, _, _ => none
  | f + 1, cs, acc =>
    if (kw [w!"such", w!"that"] cs).isSome || (followingProperty cs).isSome || clauseEnd cs ||
        ((kw [w!"with"] cs).isSome && (match acc with | .m _ :: _ => true | _ => false) && (withConds cs).isSome) then
      some (acc.reverse, cs)
    else match cs with
      | [] => none
      | c :: rest => countedNP f rest (c :: acc)

/-- `there is|exists [a constant] $C>0$ such that CLAUSE`; `sub` reads the clauses
after `such that`. -/
def existenceWith (sub : List Chunk → Option (Clause × List Chunk)) (cs : List Chunk) :
    Option (Clause × List Chunk) := do
  let r ← kw [w!"there", w!"is"] cs <|> kw [w!"there", w!"exists"] cs <|> kw [w!"there", w!"are"] cs <|>
    kw [w!"there", w!"exist"] cs
  -- (a noun that says that the constants are real numbers, whatever their letters are: `named` is 1 for one constant, and 2 for all of a
  -- list, `there are constants $m$ and $M$`)
  let (named, r) : Nat × List Chunk :=
    match kw [w!"a", w!"constant"] r <|> kw [w!"a", w!"number"] r <|> kw [w!"an", w!"absolute", w!"constant"] r <|>
        kw [w!"a", w!"universal", w!"constant"] r <|> kw [w!"a", w!"real", w!"number"] r,
      kw [w!"constants"] r <|> kw [w!"absolute", w!"constants"] r <|> kw [w!"universal", w!"constants"] r with
    | some r', _ => (1, r')
    | none, some r' => (2, r')
    | none, none => (0, (kw [w!"some"] r).getD r)
  -- `there is no NP …`, `there are no NPs …`
  let (none_, r) := match kw [w!"no"] r with
    | some r' => (true, r')
    | none => (false, r)
  -- `there are infinitely many NPs [such that CLAUSE]`
  match (do
      let r1 ← kw [w!"infinitely", w!"many"] r
      let rec upToMany : Nat → List Chunk → List Chunk → Option (List Chunk × List Chunk)
        | 0, _, _ => none
        | f + 1, cs, acc =>
          if (kw [w!"such", w!"that"] cs).isSome || (followingProperty cs).isSome || clauseEnd cs then
            some (acc.reverse, cs) else
          match cs with
          | [] => none
          | c :: rest => upToMany f rest (c :: acc)
      let (np, r2) ← upToMany (r1.length + 1) r1 []
      if np.isEmpty then none else
      match followingProperty r2 <|> kw [w!"such", w!"that"] r2 with
      | some r3 => do
        let (c, r4) ← suchThatClauses sub r3
        some (Clause.infinitelyMany np (some c), r4)
      | none => some (Clause.infinitelyMany np none, r2)) with
  | some res => if none_ then none else some res
  | none =>
  -- `there are exactly two real numbers $x$ [with $φ$] such that CLAUSE`, `there is at most one
  -- integer $n$ such that …`: the number of such objects
  match (do
      if none_ then none
      let (mode, k, r1) ← countPrefix r
      -- (`exactly one`: the unique object, read below)
      if mode == 0 && k == 1 then none
      let (np, r2) ← countedNP (r1.length + 1) r1 []
      if np.isEmpty then none
      let (cond, r3) := match (if (kw [w!"with"] r2).isSome then withConds r2 else none) with
        | some (φ, r3) => ([Clause.fact φ], r3)
        | none => ([], r2)
      match followingProperty r3 <|> kw [w!"such", w!"that"] r3 with
      | some r4 => do
        let (c, r5) ← suchThatClauses sub r4
        some (Clause.countSuch np mode k (some (match cond with | [] => c | φ => .both (φ ++ [c]))), r5)
      | none => match cond with
        | [φ] => if clauseEnd r3 then some (Clause.countSuch np mode k (some φ), r3) else none
        | _ => some (Clause.countSuch np mode k none, r3)) with
  | some res => some res
  | none =>
  -- `there are integers $a,b$ with $a+b=1$`, `there are real numbers $x_1,\ldots,x_n$
  -- [with $φ$] such that CLAUSE`: a variable for each (a sequence is one); without
  -- `such that`, the condition after `with` is the clause
  -- (`there are no positive integers $x,y,z$ with $φ$`: none such)
  let noneOf (c : Clause) : Clause := if none_ then Clause.noneExist c else c
  match (do
      let ws0 := r.takeWhile fun (c : Chunk) => match c with | .w _ | .p 45 => true | _ => false
      -- (`integers $x$ and $y$`, as `integers $x,y$`)
      let (ts, r1) ← joinedVars (r.drop ws0.length)
      -- `there are distinct primes $p,q$`: a condition on all of them
      let (ws, ps) := collectiveWords 8 ws0
      if ws.isEmpty then none else
      let vars ← ((seqBound ts).map fun _ => [ts]) <|> splitVars ts
      let together : List Bind ← if ps.isEmpty then some [] else (collectiveCond ps vars ws).map ([Bind.ifCond ·])
      let nouns : List Bind := vars.map (fun v => Bind.noun (ws ++ [Chunk.m v])) ++ together
      match withConds r1 with
      | some (φ, r2) =>
        match followingProperty r2 <|> kw [w!"such", w!"that"] r2 with
        | some r3 => do
          let (c, r4) ← suchThatClauses sub r3
          some (noneOf (Clause.thereIs (.many (nouns ++ [Bind.ifCond φ])) c), r4)
        | none => if clauseEnd r2 then some (noneOf (Clause.thereIs (.many nouns) (.fact φ)), r2) else none
      | none => do
        let r2 ← followingProperty r1 <|> kw [w!"such", w!"that"] r1
        let (c, r3) ← suchThatClauses sub r2
        some (noneOf (Clause.thereIs (.many nouns) c), r3)) with
  | some res => some res
  | none =>
  -- `there exist NP, NP, and NP [satisfying DISPLAY] [such that CLAUSE, CLAUSE]`
  match (do
      -- the noun phrases: up to `satisfying`, `such that` or the end; a comma before a
      -- word (or `, and`) separates them
      let rec nps : Nat → List Chunk → List Chunk → List (List Chunk) → Option (List (List Chunk) × List Chunk)
        | 0, _, _, _ => none
        | f + 1, cs, cur, acc =>
          let stop := (kw [w!"satisfying"] cs).isSome || (kw [w!"such", w!"that"] cs).isSome ||
            (followingProperty cs).isSome || isEnd cs || (match cs with | .p 59 :: _ => true | _ => false)
          if stop then
            if cur.isEmpty then none else some ((cur.reverse :: acc).reverse, cs)
          else match cs with
            | .p 44 :: .w a :: rest =>
              if cur.isEmpty then none else
              let rest := if a == w!"and" then rest else .w a :: rest
              nps f rest [] (cur.reverse :: acc)
            | c :: rest => nps f rest (c :: cur) acc
            | [] => none
      let (list, r1) ← nps (r.length + 1) r [] []
      -- `and` before the last one without a comma: `a set $K$ and a force $f$`
      let list := list.flatMap fun np =>
        let rec splitAnd : Nat → List Chunk → List Chunk → List (List Chunk)
          | 0, cs, cur => [cur.reverse ++ cs]
          | _ + 1, [], cur => [cur.reverse]
          | f + 1, .w a :: .w d :: rest, cur =>
            if a == w!"and" && (d == w!"a" || d == w!"an") && !cur.isEmpty then
              cur.reverse :: splitAnd f (.w d :: rest) []
            else splitAnd f (.w d :: rest) (.w a :: cur)
          | f + 1, c :: rest, cur => splitAnd f rest (c :: cur)
        splitAnd (np.length + 1) np []
      let hasSat := (kw [w!"satisfying"] r1).isSome
      let unique := match list with
        | (.w a :: .w b :: _) :: _ => (a == w!"exactly" && b == w!"one") || (a == w!"a" && b == w!"unique")
        | _ => false
      -- (each object is a noun phrase: `there is $c>0$ such that …` is read below)
      if unique || list.any (fun np => match np with | .w _ :: _ => false | _ => true) then none else
      -- `satisfying DISPLAY|$φ$`
      let (sat, r2) ← match kw [w!"satisfying"] r1 with
        | some r' =>
          match display r' with
          | some (m, _, r'') => some ([Clause.fact m], r'')
          | none => do
            let (m, r'') ← formula r'
            some ([Clause.fact m], r'')
        | none => some ([], r1)
      -- (`there is no integer $n$ such that $n<8$, and $a>1$`: after one condition, a comma and `and`, what names none of the objects is a statement of its
      -- own. `r`: the words of the clause, and what follows them)
      let own : List MTok := list.flatMap npLetters
      let another (cs r r' : List Chunk) (acc : List Clause) : Bool :=
        acc.length == 1 && (punct 44 cs >>= kw [w!"and"]).isSome && (punct 44 cs >>= kw [w!"and", w!"consequently"]).isNone && !own.isEmpty &&
          !namesOuter own (r.take (r.length - r'.length))
      -- `such that CLAUSE[, CLAUSE]*` (a display is a clause)
      let rec more : Nat → List Chunk → List Clause → Option (List Clause × List Chunk)
        | 0, cs, acc => some (acc.reverse, cs)
        | f + 1, cs, acc =>
          -- `, and consequently CLAUSE`: one more condition (that follows from the others)
          let cs' := (punct 44 cs).map fun r =>
            let r := (kw [w!"and"] r).getD r
            (kw [w!"consequently"] r).getD r
          match cs' with
          | some r =>
            match display r with
            | some (m, _, r') => if another cs r r' acc then some (acc.reverse, cs) else more f r' (Clause.fact m :: acc)
            | none =>
              match sub r with
              | some (c, r') =>
                let (c, r'') := everyNPAfter c r'
                if another cs r r'' acc then some (acc.reverse, cs) else more f r'' (c :: acc)
              | none => some (acc.reverse, cs)
          | none =>
            -- `such that $φ$ and $ψ$`: one more condition, as after one object
            match (do
                let r1 ← kw [w!"and"] cs
                let (c', r2) ← underBinder sub r1 <|> sub r1
                some (everyNPAfter c' r2)) with
            | some (c', r2) => more f r2 (c' :: acc)
            | none => some (acc.reverse, cs)
      -- (a display may end with a comma)
      let r2 := if hasSat then match punct 44 r2 with
          | some r' => if (kw [w!"such", w!"that"] r').isSome then r' else r2
          | none => r2
        else r2
      let (conds, r5) ← match followingProperty r2 <|> kw [w!"such", w!"that"] r2 with
        | some r3 => do
          let (c, r4) ← (display r3).map (fun (m, _, r') => (Clause.fact m, r')) <|> underBinder sub r3 <|> sub r3
          let (c, r4) := everyNPAfter c r4
          let (cs, r5) ← more 6 r4 [c]
          -- (`such that $A$ and such that $B$`)
          if (suchThatAgain r5).isNone then some (cs, r5) else
          let (c, r5) ← suchThatClauses sub r3
          some ([c], r5)
        | none => some ([], r2)
      -- (one object with at most one condition is `there is a NP such that …` below)
      if list.length < 2 && !hasSat && !none_ && conds.isEmpty then none else
      -- `an integer $Q(\nu)$`: the variable `Q`, for which `Q(\nu)` stands in the conditions
      let rw := list.map fun np => match np.reverse with
        | .m ts :: rest =>
          match (if namesObject rest then depBinder ts else none) with
          | some (toks, al, nm, []) => ((Chunk.m toks :: rest).reverse, [(al, nm)])
          | _ => (np, [])
        | _ => (np, [])
      let list := rw.map (·.1)
      let als := rw.flatMap (·.2)
      let conds := (sat ++ conds).map fun c => if als.isEmpty then c else Clause.aliased als c
      let c := Clause.existsNPs list conds
      some (if none_ then Clause.noneExist c else c, r5)) with
  | some res => some res
  | none =>
  -- `there is no $x\in A$ with $φ$`, `there are no $x,y\in A$ such that CLAUSE`: no element of
  -- the set is so; also of letters alone, `there is no $x$ with $φ$`, `there are no $x$ and $y$ such that CLAUSE`
  match (do
      if !none_ then none
      let (ts, r1) ← joinedVars r
      let (vs, d) ← binderMath ts <|> bareBinder ts
      let r2 ← followingProperty r1 <|> kw [w!"such", w!"that"] r1 <|> kw [w!"with"] r1 <|> kw [w!"satisfying"] r1
      let (c, r4) ← suchThatClauses sub r2
      some (Clause.noneExist (Clause.thereIs (.every vs d) c), r4)) with
  | some res => some res
  | none =>
  -- (`there is no …` is read only as above, never as an existence)
  if none_ then none else
  -- `there is exactly one NP [such that …]`, `there is a NP …`
  match (do
      let (unique, r) ← (kw [w!"exactly", w!"one"] r).map (true, ·) <|> (kw [w!"a", w!"unique"] r).map (true, ·) <|>
        (kw [w!"a"] r).map (false, ·) <|> (kw [w!"an"] r).map (false, ·) <|> (kw [w!"one"] r).map (false, ·)
      -- the noun phrase ends at `such that` or at the end of the clause
      let rec upTo : Nat → List Chunk → List Chunk → Option (List Chunk × List Chunk)
        | 0, _, _ => none
        | f + 1, cs, acc =>
          if (kw [w!"such", w!"that"] cs).isSome || (followingProperty cs).isSome || clauseEnd cs then
            some (acc.reverse, cs) else
          match cs with
          | [] => none
          | c :: rest => upTo f rest (c :: acc)
      let nounNP : Unit → Option (Clause × List Chunk) := fun _ => do
        let (np, r1) ← upTo (r.length + 1) r []
        -- `an integer $Q(\nu)$`: the variable `Q`, for which `Q(\nu)` stands
        let (np, als) := match np.reverse with
          | .m ts :: rest =>
            match (if namesObject rest then depBinder ts else none) with
            | some (toks, al, nm, []) => ((Chunk.m toks :: rest).reverse, [(al, nm)])
            | _ => (np, [])
          | _ => (np, [])
        let wrap (c : Clause) : Clause := if als.isEmpty then c else .aliased als c
        match followingProperty r1 <|> kw [w!"such", w!"that"] r1 with
        | some r2 => do
          let (c, r4) ← suchThatClauses sub r2
          some (Clause.existsNP np unique (some (wrap c)), r4)
        | none => some (Clause.existsNP np unique none, r1)
      match r with
      -- (`there is a $3$-regular graph`: a noun phrase whose first word has a formula before it)
      | .m _ :: .p 45 :: .w _ :: _ => nounNP ()
      -- `there is a unique $y\in C$ with …`: one variable with its domain
      | .m ts :: r1 =>
        if !unique then none else
        -- (a letter alone, `there is a unique $x$ with …`: a real number, not an index letter)
        let ts : List MTok ← match binderMath ts, bareBinder ts with
          | some ([_], _), _ => some ts
          | none, some ([v], _) => if Math.isIndexLetter v then none else some ts
          | _, _ => none
        match followingProperty r1 <|> kw [w!"such", w!"that"] r1 <|> kw [w!"with"] r1 with
        | some r2 => do
          let (c, r4) ← suchThatClauses sub r2
          some (Clause.existsNP [.m ts] true (some c), r4)
        | none => if clauseEnd r1 then some (Clause.existsNP [.m ts] true none, r1) else none
      | .w _ :: _ => nounNP ()
      | _ => none) with
  | some res => some res
  | none =>
  -- `there are $c_1,c_2>0$ and $b_0$ such that`: several constants, each a bound or a
  -- name (a real number)
  let one (named : Bool) (cs : List Chunk) : Option (Bind × List (MT × MT) × List Chunk) :=
    -- `an integer $n_0\ge3$`: a noun phrase of words and its variable
    (do
      let r ← kw [w!"a"] cs <|> kw [w!"an"] cs
      let ws : List Chunk := r.takeWhile fun c => match c with
        | Chunk.w w => w != w!"such" && w != w!"and"
        | _ => false
      if ws.isEmpty then none else
      match r.drop ws.length with
      | Chunk.m ts :: r' =>
        -- `an integer $Q(\nu)$`: the variable `Q`
        match (if namesObject ws.reverse then depBinder ts else none) with
        | some (toks, al, nm, []) => some (Bind.noun (ws ++ [Chunk.m toks]), [(al, nm)], r')
        | some _ => none
        | none => some (Bind.noun (ws ++ [Chunk.m ts]), [], r')
      | _ => none) <|> do
    let (ts, r1) ← mathChunk cs
    -- `$c(C)>0$`, `$Q=Q(\nu)$`: the constant, and its name
    let (ts, als) := match depBinder ts with
      | some (toks, al, nm, rest) =>
        -- (the bound after the name, as tokens: from the formula after the first relation)
        let i := ts.findIdx? fun t => (Math.relOf t).isSome
        let boundToks := match rest, i with
          | [], _ => some []
          | _, some i =>
            -- `Q=Q(\nu)>0`: after the second relation
            let after := ts.drop (i + 1)
            if (match ts[i]? with | some t => Math.relOf t == some Rel.eq | none => false) then
              match after.findIdx? fun t => (Math.relOf t).isSome with
              | some j => some (after.drop j)
              | none => some []
            else some (ts.drop i)
          | _, none => none
        match boundToks with
        | some bt => (toks ++ bt, [(al, nm)])
        | none => (ts, [])
      | none => (ts, [])
    let domain (v : Codes) : MT := if named then .id w!"\\mathbb{R}" else bareDomain v
    let b ← (do let (vs, d) ← (if named then nounMath ts else binderMath ts); some (Bind.every vs d)) <|>
      (match readFormula ts with
        | some (.id v) => some (Bind.every [v] (domain v))
        | some (.sub (.id k) (.id i)) => some (Bind.every [k ++ [95] ++ i] (domain k))
        | some (.sub (.id k) (.num n)) =>
          some (Bind.every [k ++ [95] ++ (Nat.toDigits 10 n).map Char.toNat] (domain k))
        | _ => none)
    some (b, als, r1)
  let rec moreConsts : Nat → List Chunk → List Bind → List (MT × MT) → List Bind × List (MT × MT) × List Chunk
    | 0, cs, acc, als => (acc.reverse, als, cs)
    | f + 1, cs, acc, als =>
      match ((punct 44 cs).bind fun r => (kw [w!"and"] r).getD r |> some) <|> kw [w!"and"] cs with
      | some r =>
        match one (named == 2) r with
        | some (b, al, r') => moreConsts f r' (b :: acc) (als ++ al)
        | none => (acc.reverse, als, cs)
      | none => (acc.reverse, als, cs)
  let (b0, al0, r1) ← one (named > 0) r
  let (bs, als, r1) := moreConsts 4 r1 [] al0
  let b := match bs with
    | [] => b0
    | bs => Bind.many (b0 :: bs)
  -- `there is a real number $r$ with $0<r<1$ such that CLAUSE`, `there is $C>0$ with $C<1$
  -- such that …`: a condition on the constants before `such that`
  let (b, r1) : Bind × List Chunk := match kw [w!"with"] r1 with
    | some _ => match withConds r1 with
      | some (φ, r') =>
        if (followingProperty r' <|> kw [w!"such", w!"that"] r').isSome then
          let b' : Bind := match b with
            | .many bs => Bind.many (bs ++ [Bind.ifCond φ])
            | b => Bind.many [b, Bind.ifCond φ]
          (b', r')
        else (b, r1)
      | none => (b, r1)
    | none => (b, r1)
  -- `such that CLAUSE`, `with the following property. CLAUSE` (the next sentence)
  let r2 ← followingProperty r1 <|> kw [w!"such", w!"that"] r1
  let (c, r4) ← suchThatClauses sub r2
  some (.thereIs b (if als.isEmpty then c else .aliased als c), r4)

/-- Where a statement of its own begins after `there is …` (`r`: from the object on), if one does. `there is an $x\in A$ with $x>0$ or $B$ is empty` and
`there is an $x\in A$ such that $x>0$, or $B$ is empty` hold where both sets are empty: a clause in words is no object of `with`, and after a comma the
statement is not about `x`. With `and` it matters only where few objects are asked for: `there is no $x\in A$ with $x>0$ and $B$ is not empty`. -/
def existsApart (r : List Chunk) : Option Nat :=
  let few := (anyKw [[w!"no"], [w!"at", w!"most"]] r).isSome
  let word (c : Chunk) : Option Codes := match c with
    | .w w => if [w!"with", w!"satisfying", w!"such"].contains w then some w else none
    | _ => none
  let states (c : Option Chunk) : Bool := match c with
    | some (.m ts) | some (.d ts _) => (match readFormula ts with | some (.chain ..) => true | _ => false)
    | _ => false
  let own := npLetters (r.takeWhile fun c => (word c).isNone)
  if own.isEmpty then none else
  (List.range r.length).findSome? fun i => do
    let q ← if i == 0 then none else kw [w!"or"] (r.drop i) <|> (if few then kw [w!"and"] (r.drop i) else none)
    let q := q.takeWhile fun c => match c with | .w w => w != w!"then" | .p 46 => false | _ => true
    let last ← ((r.take i).filterMap word).getLast?
    if !ownStatement q || namesOuter own q then none
    match (r[i - 1]? : Option Chunk) with
    | some (.p 44) => if (r.take (i - 1)).any fun c => match c with | .p 44 => true | _ => false then none else some (i - 1)
    | some (.m _) | some (.d ..) => if last == w!"such" || states q.head? then none else some i
    | _ => none

/-- The letters of an object that `there is …` introduces with a condition on it (`with`, `satisfying`, `such that`), somewhere in `it`. -/
def existsWithIn (it : List Chunk) : Option (List MTok) :=
  (List.range it.length).findSome? fun j => do
    let r ← anyKw [[w!"there", w!"is"], [w!"there", w!"are"], [w!"there", w!"exists"], [w!"there", w!"exist"]] (it.drop j)
    let np := r.takeWhile fun c => match c with | .w w => ![w!"with", w!"satisfying", w!"such"].contains w | _ => true
    if np.length == r.length then none else some (npLetters np)

/-- `existenceWith`, up to a statement of its own (`existsApart`). -/
def thereIsWith (sub : List Chunk → Option (Clause × List Chunk)) (cs : List Chunk) : Option (Clause × List Chunk) :=
  let apart : Option Nat := do
    let r ← anyKw [[w!"there", w!"is"], [w!"there", w!"are"], [w!"there", w!"exists"], [w!"there", w!"exist"]] cs
    let k ← existsApart r
    some (cs.length - r.length + k)
  match apart with
  | none => existenceWith sub cs
  | some k => do
    let (c, r) ← existenceWith sub (cs.take k ++ [.p 46])
    if isEnd r then some (c, cs.drop k) else none

/-- `there is …` with plain clauses as its conditions. -/
def thereIs0 (cs : List Chunk) : Option (Clause × List Chunk) := thereIsWith clause cs

/-- `there is …`; a condition may itself be `there is …` (`…, and consequently there are
no NPs such that …`). -/
def thereIs (cs : List Chunk) : Option (Clause × List Chunk) :=
  thereIsWith (fun r => thereIs0 r <|> clause r) cs

/-- Further statements `and CLAUSE` (`stmt` reads one), as long as `ok` holds of the words of each. -/
def moreClauses (stmt : List Chunk → Option (Clause × List Chunk)) (ok : List Chunk → Bool) :
    Nat → List Chunk → List Clause → List Clause × List Chunk
  | 0, r, acc => (acc.reverse, r)
  | f + 1, r, acc =>
    match (do
        let r1 ← kw [w!"and"] r
        let (c, r2) ← stmt r1
        if ok (r1.take (r1.length - r2.length)) then some (c, r2) else none) with
    | some (c, r2) => moreClauses stmt ok f r2 (c :: acc)
    | none => (acc.reverse, r)

/-- A hypothesis that begins with its binders: `for every $S\in D$ there is …`, `for all
$x,y\in V$ we have $x\preceq y$`, `every $u\in V$ satisfies $φ$` (after `Suppose that`, `If`):
the clause under them. -/
def quantHypN : Nat → List Chunk → Option (Clause × List Chunk)
  | 0, _ => none
  | f + 1, cs =>
    (do
      let (b, r) ← binder cs
      -- (a comma, or the verb of the clause at once: `for every $S\in D$ there is …`; or a clause that begins with a quantifier,
      -- `for every $x\in A$ every $y\in A$ satisfies …`)
      let r ← punct 44 r <|> (match r with
        | .w w :: _ => if verbAfterBinder w || w == w!"every" || w == w!"each" || w == w!"for" then some r else none
        | _ => none)
      let r := (kw [w!"we", w!"have", w!"that"] r <|> kw [w!"we", w!"have"] r <|> kw [w!"it", w!"holds", w!"that"] r).getD r
      let stmt (r : List Chunk) : Option (Clause × List Chunk) := thereIs r <|> clause r <|> everyIsClause r <|> quantHypN f r
      let (c, r') ← stmt r
      -- (`for all $u,w\in X$, $φ$ and every path from $u$ to $w$ …`: a further statement that names a letter of the binder is under it
      -- too; one that names none is not taken here)
      let vs := shallowVars b
      let names (cs : List Chunk) : Bool := cs.any fun c => match c with
        | .m ts | .d ts _ => ts.any fun t => match t with
          | .id v => vs.contains v
          | .cmd n => vs.contains (92 :: n)
          | _ => false
        | _ => false
      let (more, r'') := moreClauses stmt names 6 r' []
      some (.under b (if more.isEmpty then c else .both (c :: more)), r'')) <|>
    (do
      let .w q :: .m ts :: .w sat :: r := cs | none
      if !(q == w!"every" || q == w!"each" || q == w!"Every" || q == w!"Each") then none
      if !(sat == w!"satisfies" || sat == w!"satisfy") then none
      let (vs, d) ← binderMath ts
      -- (`every $x\in A$ satisfies $x>0$ and $B$ is not empty`: two statements)
      match clauseApart (npLetters [.m ts]) r with
      | none => do
        let (c, r') ← clause r
        some (.under (.every vs d) c, r')
      | some k => do
        let (c, r') ← clause (r.take k ++ [.p 46])
        if isEnd r' then some (.under (.every vs d) c, r.drop k) else none)

/-- `quantHypN`, with enough steps for binders one inside the other. -/
def quantHyp (cs : List Chunk) : Option (Clause × List Chunk) := quantHypN 4 cs

/-- The letters that `there is …` binds, as its words show them (`cs`: from `there` to the words
before `such that`, `with`): those of each formula that does not stand after a preposition
(`a homomorphism $f$ from $G$ to $H$`: `f` alone), up to its relation or its colon. -/
def thereLetters (cs : List Chunk) : List MTok :=
  let rec go : Bool → List Chunk → List MTok
    | _, [] => []
    | skip, c :: r => match c with
      | .w w => go ([w!"of", w!"from", w!"to", w!"in", w!"on", w!"over", w!"into", w!"onto", w!"between", w!"by", w!"under", w!"at", w!"for"].contains w) r
      | .m ts =>
        (if skip then [] else
          (ts.takeWhile fun t => match t with
            | .id _ | .digit _ | .sym 44 | .sym 95 | .lb | .rb => true | _ => false).filter fun t => match t with | .id _ => true | _ => false) ++ go false r
      | _ => go false r
  go false cs

/-- `there is $x$ such that $φ$ if and only if $ψ$`, where `ψ` does not name `x`: the existence is
one side of the equivalence, `(∃ x, φ) ↔ ψ`. (`∃ x, (φ ↔ ψ)` says less: it holds as soon as `ψ` is
false and `φ` is false for one `x`.) If `ψ` names `x`, the sentence is none of this form: `some none`. If `ψ`
is not read, neither is the sentence: `none`. With a binder of its own in the sentence it is left to
`Leanify/Compose.lean`. -/
def thereIff (cs : List Chunk) : Option (Option (Clause × List Chunk)) :=
  let iffW := [w!"if", w!"and", w!"only", w!"if"]
  if (kw [w!"there"] cs).isNone then some none else
  match (List.range cs.length).find? fun i => (kw iffW (cs.drop i)).isSome with
  | none => some none
  | some i =>
    let left := cs.take i
    let right := cs.drop (i + 4)
    let isCond (c : Chunk) : Bool := match c with
      | .w w => [w!"such", w!"with", w!"satisfying", w!"for", w!"whose"].contains w | _ => false
    let binds (c : Chunk) : Bool := match c with
      | .w w => [w!"for", w!"every", w!"each", w!"all", w!"any", w!"if", w!"then", w!"whenever", w!"when", w!"where"].contains w
      | .p 46 | .p 59 | .p 58 => true
      | _ => false
    let xs := thereLetters (left.takeWhile (!isCond ·))
    let names : Bool := right.any fun c => match c with
      | .m ts | .d ts _ => xs.any ts.contains
      | _ => false
    let rightStart : Bool := match right with | .w w :: _ => [w!"for", w!"every", w!"each"].contains w | _ => false
    if xs.isEmpty || !left.any isCond || names then some none else
    if left.any binds || (!rightStart && right.any fun c => match c with
        | .w w => [w!"for", w!"every", w!"each", w!"all", w!"any", w!"if"].contains w | _ => false) then none else
    match thereIs0 (left ++ [.p 46]), (if rightStart then quantHyp right else thereIs0 right <|> clause right) with
    | some (p, r), some (q, r') => if isEnd r then some (some (.iffC p q, r')) else none
    | _, _ => none

/-- The statements of the second side of an equivalence, joined by `and` (`stmt` reads one): all of them belong to it. Not read: `or`
beside them, and a statement after one that begins with `for every …` which neither names a letter of that phrase nor begins with a
quantifier of its own (`for every $x\in A$ we have $x<0$ and $n>3$`: the words do not show whether the phrase is about it too). -/
def sideClauses (stmt : List Chunk → Option (Clause × List Chunk)) (opens : List Chunk → Bool) :
    Nat → List Chunk → List Clause → Option (List Clause × List Chunk)
  | 0, _, _ => none
  | f + 1, r, acc => do
    let underFor : Bool := match r with | .w w :: _ => w == w!"for" | _ => false
    let (c, r1) ← stmt r
    if (kw [w!"or"] r1).isSome then none else
    match kw [w!"and"] r1 with
    | some r2 => if underFor && !opens r2 then none else sideClauses stmt opens f r2 (c :: acc)
    | none => some ((c :: acc).reverse, r1)

/-- `CLAUSE if and only if there is $x$ such that $φ$`, `CLAUSE if and only if for every NP $x$,
CLAUSE`: the words after `if and only if` begin a clause with a binder of its own, or have one
after `and` (`$n$ is odd and there is …`). The statements that `and` joins to it without a comma
belong to the second side (`sideClauses`). -/
def iffBinder (cs : List Chunk) : Option (Clause × List Chunk) := do
  let iffW := [w!"if", w!"and", w!"only", w!"if"]
  let i ← (List.range cs.length).find? fun i => (kw iffW (cs.drop i)).isSome
  let right := cs.drop (i + 4)
  if (List.range right.length).any fun j => (kw iffW (right.drop j)).isSome then none
  let opens (r : List Chunk) : Bool := match r with
    | .w w :: _ => [w!"there", w!"for", w!"every", w!"each"].contains w
    | _ => false
  let upTo := right.takeWhile fun (c : Chunk) => match c with | .p 44 | .p 46 | .p 59 => false | _ => true
  if !(opens right || (List.range upTo.length).any fun j => ((kw [w!"and"] (upTo.drop j)).map opens).getD false) then none
  let (p, r) ← clause (cs.take i ++ [.p 46])
  if !isEnd r then none
  -- (`every nonzero element of $R$ is a unit`: a clause about every such object)
  let stmt (r : List Chunk) : Option (Clause × List Chunk) := match r with
    | .w w :: _ => if w == w!"there" then thereIs0 r else quantHyp r <|> clause r <|> everyIsClause r
    | _ => clause r
  let (qs, r') ← sideClauses stmt opens 6 right []
  some (.iffC p (match qs with | [q] => q | qs => .both qs), r')

/-- A reason in words up to a comma: words, and formulas that state nothing (`$(U_i,V_i)$`,
no relation), with at least two words. The chunks from the comma on. -/
def wordsReason (cs : List Chunk) : Option (List Chunk) :=
  let inReason : Chunk → Bool := fun c => match c with
    | .w _ | .p 45 => true
    | .m ts => match readFormula ts with
      | some (.chain _ _) | some (.land _ _) | some (.lor _ _) | some (.limp _ _) | some (.liff _ _)
      | some (.lnot _) | some (.quant ..) | none => false
      | _ => true
    | _ => false
  let part := cs.takeWhile inReason
  let nw := (part.filter fun c => match c with | .w _ => true | _ => false).length
  let rest := cs.drop part.length
  match rest with
  | .p 44 :: r =>
    if nw < 2 || refutes (spokenWords part) then none else
    -- (a relative clause in words after a comma belongs to the reason: `since the
    -- hypothesis applies to $C_\varepsilon$, whose maximal correlation is $1$,`)
    match r with
    | .w w :: r' =>
      if w == w!"whose" || w == w!"which" then
        match r'.dropWhile inReason with
        | .p 44 :: r'' => some (.p 44 :: r'')
        | _ => some rest
      else some rest
    | _ => some rest
  | _ => none

/-- A clause with its leading citations: `By CITE, ...`, `CITE gives ...`, trailing `by CITE`. -/
def cclause (cs : List Chunk) : Option (CClause × List Chunk) :=
  let afterBy (r' : List Chunk) : List Chunk :=
    -- `By CITE, we have $φ$`: the words after the citation assert nothing
    let r' := optPunct 44 r'
    ([[w!"we", w!"have"], [w!"we", w!"obtain"], [w!"we", w!"get"], [w!"it", w!"follows", w!"that"],
      [w!"we", w!"see", w!"that"]].findSome? fun m => kw m r').getD r'
  -- a reason in words beside the citations asserts nothing: `By \eqref{a} and the substitution
  -- $t\mapsto1-t$,`, `By independence of the two observations and \eqref{a},`, `By the
  -- intermediate value theorem,`
  let byPart : Option (List Codes × List Chunk) :=
    -- `since WORDS, CLAUSE` (`and since the first $n$ observations are independent, $φ$`)
    (do let r ← kw [w!"since"] cs
        let r ← wordsReason r
        let r ← punct 44 r
        if (clause r).isNone && (thereIs r).isNone then none else
        some ([], r)) <|> do
    let r ← kw [w!"by"] cs
    match cite r with
    | some (l, r1) =>
      let (ls, r2) := moreCites 6 r1
      let r2 := match kw [w!"and"] r2 with
        | some r3 => let (n, r4) := reasonSpan r3; if n ≥ 1 && (punct 44 r4).isSome then r4 else r2
        | none => r2
      some (l :: ls, afterBy r2)
    | none =>
      -- `By the equality in the proof of Theorem~\ref{t},`: words, then citations
      match wordsCite 24 r 0 with
      | some (n, l, r1) =>
        let (ls, r2) := moreCites 6 r1
        if n == 0 || (punct 44 r2).isNone then none else some (l :: ls, afterBy r2)
      | none =>
      let (n, r1) := reasonSpan r
      if n == 0 then none else
      -- (the words may be followed by citations: `and \eqref{a}`)
      let (ls, r2) : List Codes × List Chunk := match kw [w!"and"] r1 >>= cite with
        | some (l, r3) => let (ls, r4) := moreCites 6 r3; (l :: ls, r4)
        | none =>
          -- (a word that ends the span before `and \eqref`: the span stopped at the citation)
          match r1 with
          | .r .eqref l :: r3 => let (ls, r4) := moreCites 6 r3; (l :: ls, r4)
          | _ => ([], r1)
      if (punct 44 r2).isNone then none else
      some (ls, afterBy r2)
  let (pre, r0) : List Codes × List Chunk := byPart.getD ([], cs)
  -- CITE [with $m=1$] gives $φ$; WORDS give $φ$ (`The bounds for $D$ and $\Phi^2$ give …`)
  let givesAfter (r1 : List Chunk) : Option (List Chunk) :=
    let r1 := match kw [w!"with"] r1 with
      | some r' => match r' with
        | .m _ :: r'' => r''
        | _ => r1
      | none => r1
    kw [w!"gives"] r1 <|> kw [w!"give"] r1 <|> kw [w!"yields"] r1
  match cite r0 with
  | some (l, r1) =>
    match givesAfter r1 with
    | some r2 => do
      let (m, r3) ← formula r2
      some (⟨pre ++ [l], .fact m, [], [], []⟩, r3)
    | none => do
      -- `CITE bounds $X$ by $Y$`: `X ≤ Y`
      let r2 ← kw [w!"bounds"] r1
      let (x, r3) ← formula r2
      let r4 ← kw [w!"by"] r3
      let (y, r5) ← formula r4
      some (⟨pre ++ [l], .fact (.chain x [(.le, y)]), [], [], []⟩, r5)
  | none =>
  match (do
      let (n, r1) := reasonSpan r0
      if n < 2 then none
      let r2 ← kw [w!"gives"] r1 <|> kw [w!"give"] r1
      if !givingFront (r0.take (r0.length - r1.length)) then none
      let (m, r3) ← formula r2
      some (m, r3)) with
  | some (m, r3) => some (⟨pre, .fact m, [], [], []⟩, r3)
  | none => do
    -- a hypothesis about bound variables: `if $φ$, CLAUSE`
    let (hyp, r0) : Option MT × List Chunk :=
      match (do
          let r ← kw [w!"if"] r0
          let (m, r') ← formula r
          let r'' ← punct 44 r'
          some (m, (kw [w!"then"] r'').getD r'')) with
      | some (m, r) => (some m, r)
      | none => (none, r0)
    -- a hypothesis that is a clause about bound variables: `if $n$ is even, CLAUSE`,
    -- `if $a$ and $b$ are relatively prime, then CLAUSE`
    let (hypC, r0) : Option Clause × List Chunk :=
      if hyp.isSome then (none, r0) else
      match (do
          let r ← kw [w!"if"] r0
          -- (`if there is $\mu\in\Gamma$ such that $\mu(K)=1$, then …`: an existence as a
          -- hypothesis)
          let comma (x : Clause × List Chunk) : Bool := match x.2 with | .p 44 :: _ => true | _ => false
          -- (each reading is made once: the kernel audit evaluates this without sharing)
          -- (`if $A$, $B$ and $C$, then …`: a list of hypotheses before `, then`)
          let ac := match andClauses r with
            | some x => match x.2 with
              | .p 44 :: r2 => if (kw [w!"then"] r2).isSome then some x else (listedHyps x.1 r2 <|> some x)
              | _ => some x
            | none => none
          let (h, rest) ← match ac with
            | some x => if comma x then some x else
              (match thereIs r with
                | some y => if comma y then some y else (quantHyp r <|> some x)
                | none => quantHyp r <|> some x)
            | none =>
              (match thereIs r with
                | some y => if comma y then some y else (quantHyp r <|> some y)
                | none => quantHyp r)
          let r' ← punct 44 rest
          some (h, (kw [w!"then"] r').getD r')) with
      | some (h, r) => (some h, r)
      | none => (none, r0)
    -- a clause's own binder: `for $b\in B$, CLAUSE`
    let (bs, r0) : List Bind × List Chunk :=
      match kw [w!"for"] r0 >>= mathChunk with
      | some (ts, r) =>
        match binderMath ts, punct 44 r with
        | some (vs, d), some r' => ([.every vs d], r')
        | _, _ => ([], r0)
      | none => ([], r0)
    -- (`there is $x$ such that $φ$ if and only if $ψ$`, and `CLAUSE if and only if there is …`)
    let (c, r1) ← match thereIff r0 with
      | none => none
      | some (some x) => some x
      | some none => iffBinder r0 <|> thereIs r0 <|> clause r0
    let (c, r1) := if rangeOfSide r0 r1 then (c, r1) else everyNPAfter c r1
    let c := match hyp with | some m => Clause.ifThen m c | none => c
    let c := match hypC with | some h => Clause.ifClause h c | none => c
    let post := (kw [w!"by"] r1 >>= cite) <|> (kw [w!"as", w!"specified", w!"in"] r1 >>= cite)
    let (cites, r2) := match post with
      | some (l, r2) => let (ls, r2') := moreCites 6 r2; (pre ++ l :: ls, r2')
      | none => (pre, r1)
    -- `… for $F(x)=e$`: a definition for the sentence
    let (fds, r2) : List MT × List Chunk := match kw [w!"for"] r2 >>= formula with
      | some (.chain lhs [(rel, rhs)], r3) =>
        if rel != .eq && rel != .defeq then ([], r2) else
        match lhs with
        | .app (.id _) _ | .id _ => ([.chain lhs [(.defeq, rhs)]], r3)
        | _ => ([], r2)
      | _ => ([], r2)
    -- `…, where $g(x)\coloneqq x-1$ [and $h\coloneqq …$]`
    match punct 44 r2 >>= kw [w!"where"] with
    | some r3 => do
      let (ds, r4) ← whereDefs 4 r3 []
      some (⟨cites, c, bs, ds, fds⟩, r4)
    | none => some (⟨cites, c, bs, [], fds⟩, r2)
where
  /-- A definition after `where`: `$X\coloneqq e$`, or `$X=e$` and `$F(x)=e$` with a symbol
  on the left, as after `for` (the symbol is new: `inlineClause` refuses a bound one). -/
  whereDef (m : MT) : Option MT :=
    match m with
    | .chain _ ((.defeq, _) :: _) => some m
    | .chain lhs [(.eq, rhs)] =>
      match lhs with
      | .app (.id _) _ | .id _ | .sub (.id _) _ => some (.chain lhs [(.defeq, rhs)])
      | _ => none
    | _ => none
  /-- Definitions `$X\coloneqq e$` (or `$X=e$`) separated by `,` and `and`. -/
  whereDefs : Nat → List Chunk → List MT → Option (List MT × List Chunk)
    | 0, _, _ => none
    | f + 1, cs, acc => do
      let (m, r) ← formula cs
      let m ← whereDef m
      let acc := m :: acc
      match (punct 44 r >>= fun r' => (kw [w!"and"] r').getD r' |> some) <|> kw [w!"and"] r with
      | some r' =>
        match formula r' >>= fun (m', _) => whereDef m' with
        | some _ => whereDefs f r' acc
        | none => some (acc.reverse, r)
      | none => some (acc.reverse, r)

/-- `in $L^2([0,1]^m)$`, `in $L^2$`: the space in which a formula of the field `hilbert` is
meant, which its operands say already. The chunks after it. -/
def spaceQualifier (cs : List Chunk) : Option (List Chunk) := do
  let r ← kw [w!"in"] cs
  match r with
  | .m ts :: r' =>
    match readFormula ts with
    | some (.sup (.id [76]) (.num 2)) => some r'
    | some (.app (.sup (.id [76]) (.num 2)) _) => some r'
    | some (.mul (.sup (.id [76]) (.num 2)) _) => some r'
    | _ => none
  | _ => none

/-- Words of a condition. -/
def conditionWords : List Codes := [w!"if", w!"iff", w!"whenever", w!"when", w!"unless", w!"provided"]

/-- Whether one of the words `ws` is in `cs`. -/
def anyWord (ws : List Codes) (cs : List Chunk) : Bool := cs.any fun c => match c with | .w w => ws.contains (lower w) | _ => false

/-- What follows the last condition word of `cs`, unless a clause of its own stands between the condition and the end (`$A$ if $B$, whereas $C$`). -/
def openCondition (cs : List Chunk) : Bool := match cs.reverse.findIdx? fun c => match c with | .w w => conditionWords.contains (lower w) | _ => false with
  | none => false
  | some k =>
    let tail := cs.drop (cs.length - k)
    -- (`If $A$, then $B$, so $C$`: a condition in front is one of all that follows)
    tail.any (fun c => match c with | .w w => lower w == w!"then" | _ => false) ||
    !(tail.zipIdx.any fun (c, i) => match c with
      | .p 59 => true
      | .p 44 => match tail[i + 1]? with
        | some (.w w) => nextWords.contains (lower w)
        | _ => false
      | _ => false)

/-- Whether the formula `ts` says something. -/
def relational (ts : List MTok) : Bool := match readFormula ts with | some (.chain _ (_ :: _)) => true | _ => false

/-- Whether `a` in `a, that is, r` says something in a formula of its own before its last clause, and `r` does not say it again: `$f(2)=4$, so $f$ is
tame, that is, $f(3)=9$`. The restatement is then one of the last clause, and the formula is a claim beside it. -/
def statesBefore (a r : List Chunk) : Bool :=
  let links := [w!"so", w!"hence", w!"thus", w!"therefore", w!"but", w!"whereas", w!"while", w!"consequently", w!"moreover"]
  let blocks := conditionWords ++ [w!"with", w!"such", w!"where", w!"for", w!"every", w!"each", w!"all", w!"any", w!"some", w!"no", w!"there", w!"let",
    w!"suppose", w!"assume", w!"since", w!"because", w!"of", w!"between", w!"both", w!"either", w!"neither"]
  let again (ts : List MTok) : Bool := r.any fun c => match c with | .m us | .d us _ => us == ts | _ => false
  -- (what follows the formula: a further clause, and no second subject, `$x>0$ and $y>0$ are equivalent`)
  -- (or nothing: `Clearly, $x^2\ge0$`. And a range, `$x^2\ge0$ for all $x$`)
  let goesOn (rest : List Chunk) : Bool := match rest with
    | [] => true
    | .w w :: .w q :: _ => (lower w == w!"for" && [w!"all", w!"every", w!"each", w!"any"].contains (lower q)) || lower w == w!"and" || rest.any (link links)
    | .w w :: .m _ :: .w v :: _ => if lower w == w!"and" then ![w!"are", w!"have", w!"hold", w!"imply"].contains (lower v) else rest.any (link links)
    | .w w :: _ => lower w == w!"and" || rest.any (link links)
    | .p 44 :: _ | .p 59 :: _ => true
    | _ => false
  -- (whether a statement stands here, and whether a clause starts here)
  let rec go : Bool → Bool → List Chunk → Bool
    | _, _, [] => false
    | on, start, c :: rest => match c with
      | .m ts | .d ts _ => (on && start && relational ts && !again ts && goesOn rest) || go on false rest
      | .w w =>
        let w := lower w
        if w == w!"then" || w == w!"have" || links.contains w then go true true rest
        else if w == w!"and" || w == w!"that" then go on true rest
        else go (on && !blocks.contains w) false rest
      | .p 59 => go true true rest
      | .p 44 => go on true rest
      | _ => go on false rest
  go true true a
where
  link (links : List Codes) (c : Chunk) : Bool := match c with | .w w => links.contains (lower w) || lower w == w!"and" | .p 59 => true | _ => false

/-- Whether the words `a` in `a, that is, r` have a clause before their last one, `$n^2$ is even, and $n$ is nice`: the restatement says the last one again, and what stands
before it is a claim beside it. Not where the clauses are conditions (`If $n$ is even and $n>2$, then …`, `$A$ if $B$ and $C$`). -/
def clauseBefore (a : List Chunk) : Bool :=
  let links := [w!"and", w!"so", w!"hence", w!"thus", w!"therefore", w!"but", w!"whereas", w!"while", w!"consequently", w!"moreover", w!"furthermore"]
  let inner := conditionWords ++ [w!"with", w!"such", w!"where", w!"that", w!"which", w!"who", w!"whose", w!"for", w!"every", w!"each", w!"all", w!"any",
    w!"let", w!"suppose", w!"assume", w!"since", w!"because", w!"as", w!"both", w!"either", w!"neither"]
  let link (c : Chunk) : Bool := match c with | .w w => links.contains (lower w) | .p 44 => true | _ => false
  let verb (c : Chunk) : Bool := match c with | .w w => isStatementVerb (lower w) | _ => false
  -- (a subject and its verb)
  let starts (cs : List Chunk) : Bool := match cs.dropWhile link with
    | .m ts :: rest => (match rest with | v :: _ => verb v | [] => false) || (relational ts && !(match rest with | .w _ :: _ => true | _ => false))
    | .w w :: rest => [w!"the", w!"this", w!"there", w!"it", w!"its", w!"their", w!"they"].contains (lower w) &&
        (rest.takeWhile fun c => match c with | .p _ => false | _ => true).any verb
    | _ => false
  -- (`on`: outside of a condition and of a phrase that describes an object; `seen`: a verb of a clause stands before)
  let rec go : Bool → Bool → List Chunk → Bool
    | _, _, [] => false
    | on, seen, c :: rest => match c with
      | .w w =>
        let w := lower w
        if w == w!"then" || w == w!"have" then go true false rest
        else if links.contains w then (on && seen && starts rest) || go on seen rest
        else if inner.contains w then go false seen rest
        else go on (seen || (on && isStatementVerb w)) rest
      | .p 59 => (seen && starts rest) || go true seen rest
      | .p 44 => go (on || (rest.head?.any link)) seen rest
      | _ => go on seen rest
  -- (`It follows that $n^2$ is even, and $n$ is nice`: the words up to `that` only lead to the clauses)
  let leads : Bool := match a with | .w w :: _ => [w!"it", w!"we", w!"this", w!"one", w!"i"].contains (lower w) | _ => false
  let said : List Chunk := match a.dropWhile fun c => match c with | .w w => lower w != w!"that" | _ => false with
    | .w _ :: rest => if leads then rest else a
    | _ => a
  -- (`Since $0<1$, $n^2$ is even and $n$ is nice`: the clauses stand behind the reason)
  let said : List Chunk := match said with
    | .w w :: _ => if [w!"since", w!"because", w!"as", w!"by", w!"from", w!"using", w!"applying", w!"in", w!"due", w!"thanks", w!"owing"].contains (lower w) then
        (match said.dropWhile fun c => match c with | .p 44 => false | _ => true with | _ :: rest => rest | [] => said) else said
    | _ => said
  go true false said

/-- Whether `cs` breaks off between `either` and its `or`: `either $a<b$` in `either $a<b$, that is, $b-a>0$, or $a\ge b$`. (Not `in either case`.) -/
def openEither (cs : List Chunk) : Bool :=
  let rec go : Bool → List Chunk → Bool
    | on, [] => on
    | on, c :: r => match c with
      | .w w =>
        if lower w == w!"either" then
          go (!(match r with | .w v :: _ => [w!"case", w!"cases", w!"way", w!"of", w!"one", w!"side"].contains (lower v) | _ => false)) r
        else go (on && lower w != w!"or") r
      | _ => go on r
  go false cs

/-- Whether `r` restates all of `a` in `a, that is, r`. An assumption, a condition and a definition are restated by words that say so again (`Let …,
that is, let …`), and what `a` says of the letters that it binds, by a sentence that binds them again. Otherwise `r` says what a part of `a` means
(`Suppose that $x$ is large, that is, $x>5$`; `$A$ if $B$, that is, if $C$`), and it is no statement of its own. So it is with an aim and a denial (`withholdsRestated`). -/
def restatesAll (a r : List Chunk) : Bool :=
  let opening (cs : List Chunk) : List Chunk := (cs.takeWhile fun c => match c with | .m _ => false | _ => true).take 5
  let assumed := [w!"let", w!"suppose", w!"assume"]
  let defining := [w!"called", w!"call", w!"say", w!"said"]
  let binders := [w!"every", w!"each", w!"all", w!"any", w!"some", w!"no", w!"there"]
  let letters (cs : List Chunk) : List MTok := cs.flatMap fun c => match c with
    | .m ts => ts.filter fun t => match t with | .id _ => true | .cmd n => isLetterName n | _ => false
    | _ => []
  -- (the letters after the first word that binds)
  let bound := letters (a.dropWhile fun c => match c with | .w w => !binders.contains (lower w) | _ => true)
  -- (`$x$ is large for $x>1$, that is, $x^3>1$`: the range is one of the restatement too)
  let ranged := letters ((a.zip (a.drop 1)).filterMap fun (f, d) => match f, d with
    | .w w, .m ts => if lower w == w!"for" && relational ts then some d else none
    | _, _ => none)
  (!anyWord assumed (opening a) || anyWord assumed (opening r)) && (!openCondition a || anyWord conditionWords r) &&
  (!anyWord defining a || anyWord defining r) && (anyWord binders r || !(letters r).any bound.contains) &&
  (anyWord (w!"for" :: conditionWords) r || !(letters r).any ranged.contains) && !statesBefore a r && !clauseBefore a && !openEither a &&
  !withholdsRestated (a.filterMap fun c => match c with | .w w => some (lower w) | .p 44 => some [44] | _ => none)

/-- `INFORMAL, that is, FORMAL`: the words before `, that is,` (which may state things
informally, with formulas) are restated by what follows, which is read instead. The chunks
after the first `, that is,` (none if there is none, or nothing before it, or where they restate a part of the sentence only). -/
def skipThatIs (cs : List Chunk) : Option (List Chunk) :=
  go 96 cs 0
where
  go : Nat → List Chunk → Nat → Option (List Chunk)
    | 0, _, _ => none
    | f + 1, cs', n =>
      match cs' with
      | .p 44 :: .w a :: .w b :: .p 44 :: r =>
        if a == w!"that" && b == w!"is" then (if n ≥ 1 && restatesAll (cs.take n) r then some r else none)
        else go f (cs'.drop 1) (n + 1)
      | .p 46 :: _ => none
      | _ :: r => go f r (n + 1)
      | [] => none

/-- The ranges and conditions in front of a statement: one in `if $φ$, CLAUSE`. -/
def Clause.fronts : Nat → Clause → Nat
  | 0, _ => 0
  | f + 1, c => match c with
    | .under _ c | .ifThen _ c | .ifClause _ c | .forEveryNP c _ => Clause.fronts f c + 1
    | .thereIs _ c | .aliased _ c => Clause.fronts f c
    | _ => 0

/-- The condition or the range in front of a statement that stands behind others, `if $P$, then $Q$` and `for $v\in A$, $Q$` (`cs`: the words from there on): what
follows `$Q$` stands under it too, `$A$, and if $P$, then $Q$ and $R$`. -/
def heldOn (cs : List Chunk) (c : CClause) : Option (Clause → Clause) :=
  let isIf (d : Chunk) : Bool := match d with | .w w => lower w == w!"if" | _ => false
  let before := cs.takeWhile (!isIf ·)
  -- (behind the words of a reason, `by \eqref{a}, if $P$, then $Q$`. In `$f$ is positive if $P$` the condition is one of this statement alone)
  let leads : Bool := before.length < cs.length &&
    (before.isEmpty || ((kw [w!"by"] before <|> kw [w!"since"] before).isSome && before.getLast?.any fun d => match d with | .p 44 => true | _ => false))
  if !c.binds.isEmpty then some fun k => c.binds.foldr Clause.under k else
  match c.clause with
  | .ifThen φ _ => if leads then some (.ifThen φ) else none
  | .ifClause h _ => if leads then some (.ifClause h) else none
  | _ => none

/-- Clauses separated by `, and` / `, so`, ending with the final period. `held`: what stands in front of an earlier one of them that is not the first (`heldOn`). -/
def clauses : Nat → List Chunk → List CClause → (held : Option (Clause → Clause) := none) → Option (List CClause)
  | 0, _, _, _ => none
  | f + 1, cs0, acc0, held =>
  -- (the clauses as written, or the formal restatement after `, that is,`; a local function,
  -- so that the recursion stays structural in the fuel, which the audit needs)
  let step (cs : List Chunk) (acc : List CClause) : Option (List CClause) := do
    let (c, r) ← cclause cs
    let r := (spaceQualifier r).getD r
    -- `…, which is at most $Z$` (`at least`): the last term of the claim is at most `Z`
    let (extra, r) : List CClause × List Chunk :=
      match c.clause, punct 44 r >>= kw [w!"which", w!"is", w!"at"] with
      | .fact (.chain _ rest), some r' =>
        match rest.getLast?, (kw [w!"most"] r').map (Rel.le, ·) <|> (kw [w!"least"] r').map (Rel.ge, ·) with
        | some (_, y), some (rel, r'') =>
          match formula r'' with
          | some (z, r3) => ([{ cites := [], clause := .fact (.chain y [(rel, z)]) }], r3)
          | none => ([], r)
        | _, _ => ([], r)
      | _, _ => ([], r)
    -- `…, with equality if and only if $φ$ [almost surely]`: equality in the inequality just
    -- stated holds exactly when `φ` does
    let (extra, r) : List CClause × List Chunk :=
      if !extra.isEmpty then (extra, r) else
      let ineq : Option MT := match c.clause with
        | .fact m => some m
        | .scoped m [] none none => some m
        | _ => none
      match ineq, (punct 44 r <|> some r) >>= kw [w!"with", w!"equality", w!"if", w!"and", w!"only", w!"if"] with
      | some (.chain x [(rel, y)]), some r' =>
        if rel != .le && rel != .ge then ([], r) else
        match formula r' with
        | some (m, r3) =>
          let (m, r3) := match kw [w!"almost", w!"surely"] r3 with
            | some r4 => (MT.app (.id w!"@rae") [m], r4)
            | none => (m, r3)
          ([{ cites := [], clause := .iff (.chain x [(.eq, y)]) m }], r3)
        | none => ([], r)
      | _, _ => ([], r)
    -- `…, with equality if $φ$`: equality in the inequality just stated holds when `φ` does
    let (extra, r) : List CClause × List Chunk :=
      if !extra.isEmpty then (extra, r) else
      let ineq : Option MT := match c.clause with
        | .fact m => some m
        | .scoped m [] none none => some m
        | _ => none
      match ineq, (punct 44 r <|> some r) >>= kw [w!"with", w!"equality", w!"if"] with
      | some (.chain x [(rel, y)]), some r' =>
        if rel != .le && rel != .ge then ([], r) else
        match formula r' with
        -- (`Compile.laterIfC` knows it by `.scoped` and leaves it under the conditions of the inequality)
        | some (m, r3) => if isEnd r3 then ([{ cites := [], clause := .ifThen m (.scoped (.chain x [(.eq, y)]) [] none none) }], r3) else ([], r)
        | none => ([], r)
      | _, _ => ([], r)
    -- (`$A$, and if $P$, then $Q$ and $R$`. A further statement with a condition or a range of its own is left to `Leanify/Compose.lean`)
    let own := if acc.isEmpty then none else heldOn cs c
    if own.isNone && held.isSome && (!c.binds.isEmpty || c.clause.fronts 8 != 0) then none
    let c := match own, held with
      | none, some h => { c with clause := h c.clause }
      | _, _ => c
    let held := own <|> held
    let extra := match held with
      | some h => extra.map fun k => { k with clause := h k.clause }
      | none => extra
    let acc := extra ++ c :: acc
    -- a reason in words only (`…, since the square root is injective.`) asserts nothing
    -- (and formulas that state nothing: `…, since $W_r$ is the copula of $(U,1-V)$ when …`)
    let r := match punct 44 r >>= kw [w!"since"] <|> kw [w!"since"] r with
      | some r' =>
        -- (with references to sections and their items: `of Section~\ref{s}~(d)`)
        let ws := r'.takeWhile fun c => descChunk c || match c with
          | .r _ _ | .p 40 | .p 41 | .p 44 => true
          | _ => false
        if ws.any (fun c => match c with | .w _ => true | _ => false) && isEnd (r'.drop ws.length) then r'.drop ws.length else r
      | none => r
    if isEnd r then some acc.reverse
    else
      -- `, and`, `, so`, `, whereas`, or `and` between two formulas, or `,` before a
      -- formula (`$φ$, $ψ$ and $χ$`)
      let next := (do
        let r' ← punct 44 r
        (kw [w!"and"] r' >>= showsThat) <|>
        kw [w!"and"] r' <|> kw [w!"so"] r' <|> kw [w!"whereas"] r' <|>
          -- `, which gives $φ$`, `, that is, $φ$`: the next claim. (After a condition, `$A$ if and only if $B$, that is, $φ$`, nothing says
          -- whether `φ` restates the condition or the claim)
          kw [w!"which", w!"gives"] r' <|>
          (if openCondition (cs.take (cs.length - r.length)) && !anyWord conditionWords r' then none
            else kw [w!"that", w!"is"] r' >>= punct 44) <|>
          (match r' with | .m _ :: _ => some r' | _ => none) <|>
          -- `…, with $φ$ for $v\ge\frac12$ and …`: further claims about the same objects
          (match kw [w!"with"] r' with
           | some (.m t :: r'') => some (.m t :: r'')
           | _ => none)) <|>
        -- (`$φ$ and $ψ$ if and only if $χ$`: the claim `φ`, then the equivalence, as the words
        -- stand. Where the second side is joined by `and` or `or` too, `$φ$ and $ψ$ if and only
        -- if $χ$ and $ω$`, nothing says whether `φ` is a claim of its own or a part of the first
        -- side, and the sentence is not read)
        (kw [w!"and"] r).bind fun r' =>
          let upTo := r'.takeWhile fun c => match c with | .p 44 | .p 46 | .p 59 => false | _ => true
          let iffAt := (List.range upTo.length).find? fun i => (kw [w!"if", w!"and", w!"only", w!"if"] (upTo.drop i)).isSome
          match iffAt with
          | some i => if (upTo.drop (i + 4)).any (fun c => match c with | .w w => w == w!"and" || w == w!"or" | _ => false)
              then none else some r'
          | none => some r'
      -- `…, and the two reflections satisfy DISPLAY, as well as DISPLAY`: words that only
      -- lead to the next formula
      let lead (r0 : List Chunk) : Option (List Chunk) :=
        let r1 := optPunct 44 r0
        (do
          let r2 ← kw [w!"as", w!"well", w!"as"] r1
          match r2 with | .m _ :: _ | .d .. :: _ => some r2 | _ => none) <|>
        (do
          let r2 ← kw [w!"and"] r1
          let ws := r2.takeWhile (fun (c : Chunk) => match c with | .w _ | .p 45 => true | _ => false)
          if ws.isEmpty || ws.length > 6 then none
          if !(match ws.getLast? with
              | some (.w w) => [w!"satisfy", w!"satisfies", w!"obey", w!"obeys", w!"fulfil", w!"fulfill"].contains w && !withholds (spokenWords ws)
              | _ => false) then none
          match r2.drop ws.length with | .m t :: r3 => some (.m t :: r3) | .d t l :: r3 => some (.d t l :: r3) | _ => none)
      let next := lead r <|> next
      match next with
      | some r'' => clauses f r'' acc held
      | none => none
  -- (`$x<0$, $x=0$ or $x>0$`, `$x$ is positive, $x$ is negative or $x=0$`: clauses separated by
  -- commas, the last after `or`: one of them, as `… or … or …`; read so or not at all)
  let orList : Option (List Chunk) := do
    let body := match cs0.getLast? with | some (.p 46) => cs0.dropLast | _ => cs0
    let segs : List (List Chunk) := body.foldr (fun ch (acc : List (List Chunk)) => match ch, acc with
      | .p 44, _ => [] :: acc
      | _, cur :: more => (ch :: cur) :: more
      | _, [] => [[ch]]) [[]]
    if segs.length < 2 || segs.any (·.isEmpty) then none
    let isW (w : Codes) (ch : Chunk) : Bool := match ch with | .w v => v == w | _ => false
    let last ← segs.getLast?
    if !last.any (isW w!"or") then none
    let leads := [w!"and", w!"so", w!"since", w!"where", w!"which", w!"with", w!"whereas", w!"hence", w!"thus",
      w!"that", w!"but", w!"because", w!"as", w!"for", w!"if", w!"then", w!"provided", w!"respectively"]
    let starts (sg : List Chunk) : Bool := match sg.head? with | some (.w w) => leads.contains w | _ => false
    if (segs.dropLast ++ [last.dropWhile (isW w!"or")]).any starts then none
    if segs.dropLast.any (fun sg => sg.any (isW w!"or") || sg.any (isW w!"and")) then none
    let last := last.dropWhile (isW w!"or")
    -- (`Then $x>1$, or`, before a list: the sentence goes on)
    if last.isEmpty || last.getLast?.any (isW w!"or") then none
    -- (the parts of the last item, around its `or`)
    let lastParts : List (List Chunk) := (last.foldr (fun ch (acc : List (List Chunk)) =>
      if isW w!"or" ch then [] :: acc else match acc with
        | cur :: more => (ch :: cur) :: more
        | [] => [[ch]]) [[]]).filter (!·.isEmpty)
    let items := segs.dropLast ++ lastParts
    -- (each a statement: not `$p$ is $2$, $3$ or $5$`, values of one subject)
    let bare (it : List Chunk) : Bool := match it with
      | [.m t] => match readFormula t with
        | some (.chain _ (_ :: _)) | some (.lor _ _) | some (.land _ _) | some (.lnot _) | some (.quant _ _ _ _) => false
        | _ => true
      | _ => false
    if items.any bare then none
    -- (`there is an $x$ such that $x>0$, or $B$ is empty`: without the comma the second statement would be a condition on `x`. A list after `such that`,
    -- `$x>0$, $n>3$, or $n<0$`, is one of conditions)
    if items.length == 2 && (List.range items.length).any fun i => match (items[i]?).bind existsWithIn with
      | some own => (items.drop (i + 1)).any fun q => own.isEmpty || !namesOuter own q
      | none => false then none
    some ((items.intersperse [Chunk.w w!"or"]).flatten ++ [.p 46])
  match orList with
  | some cs' =>
    match step cs' acc0 with
    | some r => some r
    | none =>
      -- (a list that a rule of its own reads, `$p$ is $2$, $3$ or $5$`: one claim; not claims
      -- split at the commas)
      match step cs0 acc0 with
      | some r => if r.length == acc0.length + 1 then some r else none
      | none => none
  | none => step cs0 acc0 <|> (skipThatIs cs0 >>= fun r => step r acc0)

/-- A definition item `the NAME [of $x$ ...] is DEF`. -/
structure DefItem where
  name : List Codes
  defn : MT
  labels : List Codes
  deriving Repr, Inhabited

/-- Whether the words `cs` of a name say something of the letters `own` of its definition: `the weight of $x$ with $x>1$`, `the weight of an integer $n$`. Such words
belong in front of the definition, where they are its domain (`Natural.objectInFront`); here they would be lost. A letter that the name introduces itself may have
a condition, `the number of integers $n$ with $n>x$`. -/
def nameRestricts (own : List Codes) (cs : List Chunk) : Bool :=
  let ids (ts : List MTok) : List Codes := ts.filterMap fun t => match t with
    | .id v => some v
    | .cmd n => if own.contains (92 :: n) then some (92 :: n) else none
    | _ => none
  let links : List Codes := [w!"of", w!"at", w!"for", w!"in", w!"on", w!"between", w!"from", w!"to", w!"by", w!"over", w!"under", w!"with", w!"and"]
  let kinds : List Codes := [w!"integer", w!"integers", w!"prime", w!"primes", w!"natural", w!"rational", w!"irrational", w!"positive", w!"negative",
    w!"nonnegative", w!"nonpositive", w!"nonzero", w!"even", w!"odd", w!"composite"]
  let compared : List Codes := [w!"greater", w!"less", w!"larger", w!"smaller", w!"such", w!"that", w!"which", w!"not"]
  -- (`of $A$ of rational numbers`: which elements the set has)
  let ofKind (r : List Chunk) : Bool :=
    let ws : List Codes := (r.takeWhile fun c => match c with | .w v => !links.contains v && !compared.contains v | _ => false).filterMap fun c => match c with
      | .w v => some v
      | _ => none
    ws != [w!"real", w!"numbers"] && ws != [w!"numbers"] && ws.getLast?.any [w!"numbers", w!"integers", w!"primes", w!"reals", w!"rationals", w!"naturals", w!"sets", w!"functions",
      w!"points", w!"vectors", w!"matrices", w!"intervals"].contains
  -- (behind the letter: `with $x>1$`, `greater than $1$`, `in $[0,1]$`)
  let says (w : Codes) (r : List Chunk) : Bool := (w == w!"of" && ofKind r) ||
    [w!"such", w!"satisfying", w!"that", w!"which", w!"whose", w!"where", w!"having", w!"greater", w!"less", w!"larger", w!"smaller", w!"strictly", w!"not",
      w!"other", w!"different", w!"between", w!"without"].contains w || (match r with
        | .w v :: _ => (w == w!"with" && v != w!"respect") || (w == w!"at" && [w!"least", w!"most"].contains v) || (w == w!"for" && v == w!"which")
        | .m ts :: _ => w == w!"with" || (w == w!"in" && ts.length > 1)
        | _ => false)
  -- `seen`: the letters that the name introduces; `ws`: the words in front, back to the last link; `behind`: a letter of `own` stands in front
  let rec go : List Codes → List Codes → Bool → List Chunk → Bool
    | _, _, _, [] => false
    | seen, ws, behind, .w w :: r =>
      -- (`the weight of a positive integer`, `… of a real number greater than $1$`: an object without a letter)
      let alone := own.length > 1 && [w!"a", w!"an", w!"any", w!"each", w!"every"].contains w && (
        let words := r.takeWhile fun c => match c with | .w v => !links.contains v && !compared.contains v | _ => false
        let has (l : List Codes) := words.any fun c => match c with | .w v => l.contains v | _ => false
        match r.drop words.length with
        | .m _ :: _ => false
        | e => has [w!"integer", w!"prime", w!"number"] && (has kinds || (match e with | .w v :: r' => says v r' | _ => false)))
      alone || (behind && says w r) || go seen (if links.contains w then [] else w :: ws) false r
    | seen, ws, _, .m ts :: r =>
      let ls := ids ts
      let opened := ws.getLast?.any [w!"a", w!"an", w!"any", w!"each", w!"every", w!"two", w!"three"].contains
      if relational ts then
        ((ids (ts.takeWhile fun t => (Math.relOf t).isNone)).any own.contains && !ls.any seen.contains && (ls.all own.contains || ws.isEmpty || opened)) || go seen [] false r
      else
        let core := match ts with | .sym 40 :: r => r.dropLast | _ => ts
        let mine := ls.any own.contains
        let bare := core.all fun t => match t with | .id _ | .sym 44 => true | .cmd n => own.contains (92 :: n) | _ => false
        (mine && bare && (opened || ws.any kinds.contains)) || go (if mine then seen else ls ++ seen) [] (mine && bare) r
    | seen, _, _, _ :: r => go seen [] false r
  go [] [] false cs

def defItem (cs : List Chunk) : Option (DefItem × List Chunk) := do
  let r := (kw [w!"the"] cs).getD cs
  -- name words, possibly with `of $x$`, until `is`
  let rec nameWords : Nat → List Chunk → List Codes → Option (List Codes × List Chunk)
    | 0, _, _ => none
    | _ + 1, [], _ => none
    | g + 1, c :: rest, acc =>
      match c with
      | .w v => if v == w!"is" || v == w!"are" then some (acc.reverse, rest) else nameWords g rest (v :: acc)
      | .m _ => nameWords g rest acc
      | _ => none
  let (name, r1) ← nameWords 16 r []
  -- (`we have that …`, `one has …`, `it holds that …`: a claim, no name)
  if (match name.head? with | some w => [w!"we", w!"one", w!"it"].contains (lower w) | none => true) then none
  let (it, r2) ← match display r1 with
    | some (m, ls, r2) => some ((⟨name, m, ls⟩ : DefItem), r2)
    | none => (formula r1).map fun (m, r2) => (⟨name, m, []⟩, r2)
  let own : List Codes := (match it.defn with | .conj ms => ms | m => [m]).flatMap fun (m : MT) => match m with | .chain l _ => MT.names 64 l | _ => []
  if nameRestricts own (r.take (r.length - r1.length - 1)) then none
  some (it, r2)

/-- The words with which a relative clause speaks of the name of an object, of its use or of its history: `, which will be used below`, `, which emphasizes the
leading ranks`. Any other relative clause says something of the object, and is no remark (`, which is negative`). `true`: the words name something
(`called the leading rank`, `we use this map`); behind the others only a place, a time or a purpose may follow (`remarkOf`). -/
def remarkOpenings : List (List Codes × Bool) :=
  let named : List (List Codes) := [[w!"called"], [w!"known", w!"as"], [w!"denoted"], [w!"due", w!"to"]]
  let said : List (List Codes) := [[w!"used"], [w!"needed"], [w!"useful"], [w!"convenient"], [w!"standard"], [w!"classical"], [w!"well", w!"known"],
    [w!"of", w!"interest"], [w!"of", w!"independent", w!"interest"], [w!"important"]]
  let how : List (List Codes) := [[], [w!"also"], [w!"often"], [w!"usually"], [w!"sometimes"], [w!"commonly"]]
  let past : List (List Codes) := [[w!"introduced"], [w!"studied"], [w!"used"], [w!"considered"], [w!"first", w!"introduced"], [w!"first", w!"studied"], [w!"first", w!"used"]]
  ([w!"emphasizes", w!"emphasises", w!"stresses", w!"highlights", w!"underlines", w!"underscores", w!"illustrates", w!"motivates", w!"explains", w!"clarifies"].map ([·]) ++
    [[w!"goes", w!"back", w!"to"], [w!"dates", w!"back", w!"to"], [w!"plays"], [w!"will", w!"play"]] ++
    (how.flatMap fun h => named.map fun p => w!"is" :: h ++ p) ++
    ([[w!"we"], [w!"we", w!"will"], [w!"we", w!"shall"], [w!"we", w!"also"]].flatMap fun h =>
      [w!"use", w!"need", w!"study", w!"consider", w!"call"].map fun p => h ++ [p])).map (·, true) ++
  ([[w!"simplifies", w!"the", w!"notation"], [w!"simplifies", w!"notation"], [w!"shortens", w!"the", w!"notation"], [w!"shortens", w!"notation"]] ++
    (how.flatMap fun h => said.map fun p => w!"is" :: h ++ p) ++ past.map ([w!"was"] ++ ·) ++ past.map ([w!"has", w!"been"] ++ ·) ++
    [w!"used", w!"needed", w!"useful", w!"convenient", w!"important", w!"studied", w!"considered"].map (fun p => [w!"will", w!"be", p])).map (·, false)

/-- The words that begin a place, a time or a purpose, behind `, which is used`. -/
def remarkOf : List Codes := [w!"in", w!"for", w!"by", w!"below", w!"later", w!"here", w!"again", w!"when", w!"whenever", w!"throughout", w!"from", w!"to", w!"since",
  w!"because", w!"as", w!"on", w!"at", w!"only", w!"repeatedly", w!"frequently", w!"often"]

/-- Whether every `and` goes on with a place, a time, a purpose or a name, `in Section 2 and in the appendix`: not `used below and negative`. -/
def joinsRemarks : List Chunk → Bool
  | [] => true
  | c :: cs => (match c, cs with
      | .w a, .w b :: _ => a != w!"and" || remarkOf.contains b || [w!"the", w!"a", w!"an", w!"of", w!"its", w!"their"].contains b
      | .w a, _ => a != w!"and"
      | _, _ => true) && joinsRemarks cs

/-- Whether the words behind `which` are a remark (`remarkOpenings`), and say nothing else of the object: not `, which is standard normal`,
`, which is used below and is negative`, `, which is needed to be negative`. -/
def isRemark (r : List Chunk) : Bool :=
  remarkOpenings.any fun (p, names) => match kw p r with
    | none => false
    | some rest =>
      !(rest.any fun c => match c with | .w w => statementVerbs.contains w || w == w!"be" | _ => false) && joinsRemarks rest &&
        (names || (match rest with | .w w :: _ => remarkOf.contains w | _ => true))

/-- Trailing bibliographic remarks without mathematical content. -/
def trailer (cs : List Chunk) : List Chunk :=
  let cs' := optPunct 44 cs
  -- words without a formula to the end of the sentence, where they are a remark that asserts nothing
  -- (`, which emphasizes the leading ranks of both variables.`). Not `, which is negative.`
  let wordsOnly (r : List Chunk) : Bool :=
    !r.isEmpty && (r.getLast? matches some (.p 46)) && r.dropLast.all fun c => match c with
      | .w _ | .p 44 | .p 45 | .r .cite _ => true
      | _ => false
  -- (behind a reference: `, and we refer to the literature for background`, `, for instance`)
  let saysNothing (r : List Chunk) : Bool := match kw [w!"which"] r with
    | some r' => isRemark r'
    | none => (kw [w!"and", w!"we", w!"refer"] r).isSome || !r.any fun c => match c with | .w w => statementVerbs.contains w | _ => false
  let tail (r : List Chunk) : List Chunk := match r with
    | .p 44 :: r' => if wordsOnly r' && saysNothing r' then [.p 46] else r
    | _ => r
  match kw [w!"as", w!"given", w!"in"] cs' <|> kw [w!"see"] cs' with
  | some (.r .cite _ :: r) => tail r
  | _ =>
    match kw [w!"from"] cs' >>= cite with
    | some (_, r) => r
    | none =>
      match punct 44 cs >>= kw [w!"which"] with
      | some r => if wordsOnly r && isRemark r then [.p 46] else cs
      | none => cs

/-- A piece of a definition `define $f:A\to B$ by PIECES`: a defining formula
(inline or displayed, possibly with its domain), or `on $D$, parametrically by
DISPLAY`. -/
inductive DefPiece where
  | formula (m : MT)
  | param (dom : MT) (m : MT)
  deriving Repr, Inhabited

/-- In a definition of `f` by its values, `f(x,y)=e` defines like `f(x,y)\coloneqq e`. -/
def piecesDefeq : DefPiece → DefPiece
  | .formula (.chain (.app (.id f) args) [(.eq, rhs)]) =>
    if args.all (fun a => match a with | .id _ => true | _ => false) then
      .formula (.chain (.app (.id f) args) [(.defeq, rhs)])
    else .formula (.chain (.app (.id f) args) [(.eq, rhs)])
  | p => p

/-- The condition of a notion the article defines. -/
inductive NotionCond where
  /-- `$φ$ [for all $u,v\in A$]` -/
  | formula (f : MT) (binds : List Bind)
  /-- `[for every $v\in A$,] the map $x\mapsto e$[, $x\in D$,] is non-increasing` -/
  | mono (binds : List Bind) (map : MT) (mono : Mono)
  /-- A clause about the subject: `A group $G$ is called nice if $G$ is abelian.` -/
  | clause (c : Clause)
  deriving Repr, Inhabited

/-- What a description describes: the least or the greatest of the numbers it names, the
only one, or how many there are. -/
inductive DescKind where
  | least | greatest | count
  /-- The only one: `the unique real number $x$ with $x^3=8$`. -/
  | unique
  deriving Repr, Inhabited, BEq

inductive Sent where
  | defClass (sym : MT) (plural : List Codes) (np : List Chunk)
  | defIs (bind : Bind) (items : List DefItem)
  | defReads (bind : Bind) (name : List Codes) (sig : MT) (disp : MT) (labels : List Codes)
  /-- `For B, define $f_b:A\to B$ by DISPLAY.`: a family of maps, one for each value of
  the binder's variable (`f_b`, `f^0_b`, `f_b^+`). -/
  | defByFamily (bind : Bind) (sig : MT) (pieces : List DefPiece) (labels : List Codes)
  | defBy (sig : MT) (pieces : List DefPiece) (labels : List Codes) (observe : Option (MT × List Codes × MT))
  | denotedBy (name : List Chunk) (sym : MT)
  | letDenote (bind : Bind) (sym : MT) (np : List Chunk)
  /-- `Let DISPLAY denote the NAME, NAME, and NAME NOUNS.`, `Let $f(x)\coloneqq e$ denote the
  NAME NOUN.`: definitions, each named by one of the names, of objects of the noun. The
  variables of a definition range over the arguments of the noun's objects (of a copula:
  the points of `[0,1]`), and that each defined object is such an object is a claim. -/
  | defsNamed (defs : List MT) (labels : List Codes) (np : List Chunk)
  /-- `Let $Y$ be an integrable random variable with continuous distribution function $F$`
  and `let $Z$ be uniformly distributed on $[0,1]$ and defined on the same probability
  space`: the two random variables of a result. Together they are a random pair, which
  the result is about through its joint law. -/
  | randomVar (y : Codes) (integrable : Bool) (df : Option Codes) (continuous : Bool)
  | uniformVar (z : Codes) (dom : MT)
  /-- `For B, let $a_n$ be a NP.`, `Let $a_n$ be a NP for every B.`: a family of such objects,
  one for each index that `B` binds; `obj` binds one of them, named `name`. -/
  | letFamily (bind : Bind) (name : Codes) (index : Codes) (obj : Bind)
  /-- `For B, [set $X\coloneqq e$ and] let $S$ be NP[, where $sig$ is given by DISPLAY]`. -/
  | defSteps (bind : Bind) (sets : List MT) (sym : MT) (np : List Chunk) (whereDef : Option (MT × MT × List Codes))
  | weSay (subj : List Chunk) (phrase : List Codes) (obj : List Chunk) (cond : MT)
      (vars : List Codes) (dom : MT)
  | claims (topic : Topic) (binds : List Bind) (cs : List CClause)
  /-- `Set $X\coloneqq e$.`, `Define DISPLAY.`, `The NAME is $X\coloneqq e$.`, and
  under a binder `For B, set $f(x)\coloneqq e$.`: definitions of constants (or of
  functions of the binder's variable), possibly several, each `\coloneqq`. -/
  | constDefs (bind : Option Bind) (defs : List MT) (labels : List Codes)
  /-- `[For B,] let $L$ be|denote DESC`, `Define $L$ to be|as DESC`, `[We] write $L$ for
  DESC`, `[We] denote by $L$ DESC`, where DESC is `the least|smallest|minimal NP $m$ [such
  that|for which CLAUSE]`, `the largest|greatest|maximal …` or `the number of NPs [$m$]
  [such that|for which CLAUSE]`: the definition of a symbol, or of a function of the
  variables written in it (`j(n)`), by a description. `asNotation` is the reading of `We
  write $L$ for the WORDS` as a notation for an operation of the vocabulary (`the greatest
  common divisor of $a$ and $b$`), which comes first. -/
  | defDesc (bind : Option Bind) (lhs : MT) (kind : DescKind) (np : List Chunk) (cond : Option Clause)
      (asNotation : Option (Nat × List Chunk))
  /-- `fix $B$ [and define|set|put DEFS]`: the binder stays fixed for the following
  sentences of the section (its variable names the same object until the section
  ends or the variable is fixed again); the definitions are made under it. -/
  | fix (bind : Bind) (defs : List MT) (labels : List Codes)
  /-- A convention of the running text that binds letters and says how long it holds:
  `Throughout, $K$ denotes a field.`, `In this paper, let $G$ be a group.` (`wide`: to the
  end of the article), `Throughout this section, $X$ is a metric space.`, `We fix a ring
  $R$.` (to the end of the section). A result after it that uses such a letter and does
  not bind it has the binder as a hypothesis. -/
  | fixScope (wide : Bool) (binds : List Bind)
  /-- `Let $x\in A$.` in a result: `x` is bound for the rest of the result. -/
  | assume (bind : Bind)
  /-- Functions given by a value at one point and their derivative:
  `[For B, set DEFS, and] define continuous functions $f,g:A\to\R$ by $f(a)=c$, …,
  and DISPLAY` or `Let $f,g:A\to\R$ be continuous, normalized by $f(a)=c$ and …,
  with derivatives DISPLAY`, where the display gives `f'(x)` (piecewise). -/
  | defDeriv (bind : Option Bind) (sets : List MT) (names : List MT) (dom cod : MT) (anchors : List MT)
      (derivs : MT) (labels : List Codes)
  /-- `We call a NOUN $x$ NAME [(ABBR)] if COND.`, `[A NOUN] $x$ is called NAME [(ABBR)]
  if COND.`, `$x$ is NAME (ABBR) if COND.`: a notion of the article. `subj` is the noun
  phrase with its variable, or the variable alone (the subject of the previous notion). -/
  | defNotion (subj : List Chunk) (name : List Codes) (abbr : List Codes) (cond : NotionCond) (noun : Bool)
  /-- `A NP $x$ is called [a] NAME of [a NP] $y$ if COND.`: a notion of two objects, the
  subject and the object after the preposition (`a strict divisor of $n$`, `adjacent to
  $v$`); a noun after `a`/`an`. With the preposition `@prefix`: the object stands before
  the name, `$k$-NAME` (`A positive integer $n$ is called $k$-smooth if …`). `more`: the
  objects after the first one, each with its preposition (`a cut set for $T$ in $G$`). -/
  | defRelNotion (subj : List Chunk) (name : List Codes) (prep : Codes) (obj : List Chunk) (cond : NotionCond)
      (noun : Bool) (more : List (Codes × List Chunk) := [])
  /-- `We say that [a NP] $x$ VERBs [WORD] [a NP] $y$ if COND.` (the verb as after a singular
  subject), `[A NP] $x$ is said to VERB [WORD] [a NP] $y$ if COND.` (`base`: as after `to`),
  and without an object (`We say that a NP $x$ VERBs if COND.`): a verb that the article
  defines. -/
  | defVerb (subj : List Chunk) (words : List Codes) (base : Bool) (obj : Option (List Chunk)) (cond : NotionCond)
  /-- A notion whose condition the grammar does not read (`We call a copula $C$
  \emph{SI} if its Markov kernel can be chosen such that …`): prose, but its noun
  phrase is the subject of the notions that follow (`$C$ is \emph{LTD} if …`). -/
  | notionSubject (subj : List Chunk)
  /-- `Let $C$ be a NP[, and let $u,v\in A$][, and let $X\coloneqq e$, …].`, `Let
  $a,b\in A$, and let $X\coloneqq e$.`: variables of the rest of the result or proof,
  and definitions local to it. -/
  | assumeAll (binds : List Bind) (defs : List MT)
  /-- `Let $x$, $y$ and $z$ be as in Theorem~\ref{t}.`: the variables of the result `t`,
  with its hypotheses (the letters are all of its variables). -/
  | asIn (vars : List Codes) (label : Codes)
  /-- `Let $m$ be such that CLAUSE[, and let $X\coloneqq e$]`: a variable of the rest of the
  result or proof, chosen with the property that the clause states (a hypothesis about it),
  and definitions. -/
  | letSuchThat (v : Codes) (hyp : Clause) (defs : List MT)
  /-- `[DESCRIPTION,] we can find a NP $X$ such that CLAUSE`: an object of the noun phrase,
  chosen with the property that the clause states (a hypothesis about it). -/
  | letSuchThatNP (np : List Chunk) (hyp : Clause)
  /-- `Assume [that] CLAUSE [and CLAUSE].`, `Suppose …`, `We assume …`, `Assume further that
  …`, `Suppose, for contradiction, that …`: hypotheses of the following sentences of the
  result or proof (of the list item, inside one), until the proof or the item ends, a
  contradiction refutes them, or another case takes their place. `additive`: the words
  say that the hypothesis belongs to the one made before (`further`, `moreover`, `in
  addition`): the two end together; `caseLike`: they say that another case begins
  (`now`, `next`, `instead`, `conversely`): the hypothesis takes the place of the latest
  assumption of the proof; `contra`: made to be refuted (`for contradiction`).
  `asBinder`: the single formula `$x\in A$` as a binder, when its variable is new (as
  `Let $x\in A$.`). -/
  | suppose (hyps : List Clause) (additive caseLike contra : Bool) (asBinder : Option Bind)
  /-- `\item \emph{[Case 1:] CLAUSE [and CLAUSE].}`: the heading of a case, a hypothesis
  of the sentences of its item. -/
  | caseOf (hyps : List Clause)
  /-- `This is a contradiction.`, `We obtain a contradiction.`, `This contradicts
  Lemma~\ref{l}.`: under the hypotheses made, the false statement; it ends the
  hypothesis made for contradiction. -/
  | contradiction (cites : List Codes)
  /-- `CLAUSES, a contradiction.`, `CLAUSES, which is impossible.`: the claims, and then
  the contradiction. -/
  | claimsContra (topic : Topic) (binds : List Bind) (cs : List CClause)
  /-- `We distinguish two cases.`, `We argue by contradiction.`: a sentence of a proof that
  says how the argument is organized. It asserts nothing, and is read as such, so that
  it does not leave the proof incomplete. -/
  | organizes
  /-- `For Kendall's tau, we use the kernel $F=F_{\{1\}}+F_{\{2\}}+F_{\{1,2\}}$ from the proof of
  Theorem~\ref{l}.`: the definitions of that proof are visible in this one, and the formula
  (if it states something) is a claim. -/
  | usesFrom (label : Codes) (claim : Option MT)
  /-- `Throughout, $p$ and $q$ denote integers.`, `In this paper, the letter $t$ denotes
  an integer.`: wherever one of the letters is bound, it is an integer. -/
  | letters (vars : List Codes)
  /-- `Let $\chi(G)$ denote the chromatic number of a graph $G$.`, `We write $L$ for the
  WORDS [of NPs]`: a symbol for a quantity that neither the article nor its vocabulary
  defines. `words` name it (`chromatic number`), `args` are the noun phrases of its
  arguments. It is read so only if the sentence has no other reading. -/
  | undefined (lhs : MT) (words : List Codes) (args : List (List Chunk))
  /-- `We argue by induction on $n$.`: organizes the proof, and names the variable
  that `the statement holds for $E$` is about. -/
  | inductionOn (v : Codes)
  /-- `We write $T$ for $F$` (`kind` 0), `We write $T$ if $F$` (1), `We write $T$ for
  the NAME` (2, `rhs` the words and formulas of the name): a notation of the article. -/
  | notation (kind : Nat) (rhs : List Chunk)
  /-- `By a|an WORDS we mean a|an NP.`, `Throughout, a|an WORDS means a|an NP.` (`noun`),
  `By WORDS we mean WORDS'.`, `Throughout, WORDS means WORDS'.`: a convention of the
  article for a noun or for words. -/
  | meaning (words : List Codes) (rhs : List Chunk) (noun : Bool)
  /-- `A NP $f$ belongs to $\mathcal M_\alpha$ if $φ$ for every B.`, `We say that a NP $f$
  belongs to $\mathcal M$ if for every B, $φ$.`: a class of the article (with a parameter
  in its subscript). -/
  | defMember (subj : List Chunk) (cls : MT) (cond : MT) (binds : List Bind)
  /-- `Throughout, $C$ and $C_m$ denote positive constants.`, `In the definitions below,
  $C_{j,I}>0$ and $b_{j,I},d_{j,I}\ge0$ may depend on $j,I$ and the fixed data, and are
  uniform in $\ell$.`: generic constants, each with its sign (0 any, 1 positive, 2
  non-negative); what they may depend on (formulas and word phrases), when the sentence
  says; and what they are uniform in. -/
  | generic (syms : List (MT × Nat)) (deps : Option (List (List MTok) × List (List Codes)))
      (uniform : List (List MTok) × List (List Codes))
  deriving Repr, Inhabited

/-- `$f,g:A\to B$`: several names with one signature. -/
def namesSig (ts : List MTok) : Option (List MT × MT × MT) := do
  let i ← ts.findIdx? (· == .sym 58)
  let j ← ts.findIdx? (· == .cmd w!"to")
  if j < i then none else
  let rec split : List MTok → List MTok → List (List MTok) → List (List MTok)
    | [], cur, acc => (cur.reverse :: acc).reverse
    | t :: rest, cur, acc => if t == .sym 44 then split rest [] (cur.reverse :: acc) else split rest (t :: cur) acc
  let names ← (split (ts.take i) [] []).mapM readFormula
  let dom ← readFormula ((ts.drop (i + 1)).take (j - i - 1))
  let cod ← readFormula (ts.drop (j + 1))
  some (names, dom, cod)

/-- Formulas separated by `,`, `, and` or `and` (the values of functions at points). -/
def anchorList : Nat → List Chunk → List MT → Option (List MT × List Chunk)
  | 0, _, _ => none
  | f + 1, cs, acc =>
    match formula cs with
    | some (m, r) =>
      let r' := (punct 44 r).getD r
      let r'' := (kw [w!"and"] r').getD r'
      anchorList f r'' (m :: acc)
    | none => if acc.isEmpty then none else some (acc.reverse, cs)

/-- A fixed variable: `$b\in B$`, or a condition `$\kappa>0$`. -/
def fixBinder (ts : List MTok) : Option Bind :=
  match binderMath ts with
  | some (vs, d) => some (.every vs d)
  | none =>
    match readFormula ts with
    -- `Let $\gamma$ be fixed.`: a real number
    | some (.id v) => some (.every [v] (bareDomain v))
    | some (.sub (.id k) (.num n)) => some (.every [k ++ [95] ++ (Nat.toDigits 10 n).map Char.toNat] (bareDomain k))
    | some (.sub (.id k) (.id i)) => some (.every [k ++ [95] ++ i] (bareDomain k))
    | some m => some (.ifCond m)
    | none => none

/-- `X=e` after `set`: the definition `X\coloneqq e` of a symbol (`Q`, `S_*`, `\varepsilon`) or
of a function of variables (`f(x,y)`). -/
def asDefeq : MT → MT
  | .chain lhs [(.eq, rhs)] =>
    let ok := match lhs with
      | .id _ => true
      | .sub (.id _) _ => true
      | .app (.id _) args => args.all fun a => match a with | .id _ => true | _ => false
      -- (a name with a numeral: `$\mathrm{Li}_2(x)=…$`)
      | .app (.sub (.id _) (.num _)) args => args.all fun a => match a with | .id _ => true | _ => false
      -- (a family of functions: `$F_r(x)=…$`, with the index as the subscript)
      | .app (.sub (.id _) (.id _)) args => args.all fun a => match a with | .id _ => true | _ => false
      | _ => false
    if ok then .chain lhs [(.defeq, rhs)] else .chain lhs [(.eq, rhs)]
  | m => m

def isDefeq : MT → Bool
  | .chain _ ((.defeq, _) :: _) => true
  | _ => false

/-- Whether each letter of `vs` is an argument or an index of a symbol that one of the definitions `defs` defines: `x` of `$f(x)=x^2$`, `n` of `$a_n=\frac1n$`. With `byIndex`,
an index only. -/
def shownByDefs (byIndex : Bool) (defs : List MT) (vs : List Codes) : Bool :=
  let names (as : List MT) : List Codes := if byIndex then [] else as.filterMap fun a => match a with | .id x => some x | _ => none
  let shown (m : MT) : List Codes := match m with
    | .chain (.app (.sub _ (.id p)) args) _ => p :: names args
    | .chain (.app _ args) _ => names args
    | .chain (.sub _ (.id p)) _ => [p]
    | _ => []
  !vs.isEmpty && vs.all fun v => defs.any fun m => (shown m).contains v

/-- A bound behind definitions, about letters that they show: their range, as in `Let $a_n=\frac1n$, $n\ge1$.` and `Let \[f(x)=x^2,\qquad x>0.\]` Read as a condition on a
letter of its own, it would leave `f` defined for every `x`. For an argument in the line, `Let $f(x)=x^2$, $x>0$.`, see `Natural.rangeOfDefs`. -/
def boundBehind (byIndex : Bool) (defs : List MT) (m : MT) : Option Bind := do
  let (vs, d) ← boundOf m
  if shownByDefs byIndex defs vs then some (.every vs (Math.alone d)) else none

/-- Definitions joined by `,` and `and`, inline or displayed (a display may hold
several, separated by `\qquad`). -/
def defList : Nat → List Chunk → List MT → List Codes → Option (List MT × List Codes × List Chunk)
  | 0, _, _, _ => none
  | f + 1, cs, acc, ls => do
    let (ms, ls', r) ← (do let (m, ls', r) ← display cs; some (m, ls', r)) <|>
      (do let (m, r) ← formula cs; some (m, [], r))
    let items := match ms with
      | .conj xs => xs
      -- (`\[f(x)=\frac1x,\qquad x>0\]`: a range or one more condition, `displayParts`; here a range, `boundBehind`)
      | .app (.id op) [.conj xs, .quant true vs _ _] => if op == w!"@either" && shownByDefs false xs.dropLast vs then xs else [ms]
      | m => [m]
    let acc := acc ++ items
    let ls := ls ++ ls'
    let next := (punct 44 r >>= fun r' => (kw [w!"and"] r').getD r' |> some) <|> kw [w!"and"] r
    match next with
    | some r' =>
      match defList f r' acc ls with
      | some res => some res
      | none => some (acc, ls, r)
    | none => some (acc, ls, r)

/-- A range `x\in A` or `(x,z)\in A^2` as a binder. -/
def rangeBind : MT → Option Bind
  | .chain (.id x) [(.mem, d)] => some (.every [x] d)
  | .chain (.tuple xs) [(.mem, .sup d (.num k))] => do
    let vs ← xs.mapM fun x => match x with | .id v => some v | _ => none
    if vs.length == k && k ≥ 2 then some (.every vs d) else none
  | _ => none

/-! #### Values at single points

`For $x\ne0$ we set $f(x)=x\sin\frac1x$, and $f(0)=0$.` defines one function, by a formula on a range and by its values at points that the range leaves out. -/

/-- Whether two terms are the same number, as far as they show it. -/
def sameValue (a b : MT) : Bool := match Math.numeralOf a, Math.numeralOf b with
  | some (p, q), some (r, s) => p * s == r * q
  | _, _ => Math.sameTerm 32 a b

/-- `$x\in(a,b)$`: the open interval, for one letter `x`. -/
def openPair (vs : List Codes) (d : MT) : MT := match vs, d with
  | [_], .tuple [a, b] => .ival a b true true
  | _, _ => d

/-- The range `d` of the letters `vs` together with the points `cs`, which it leaves out as its open ends or one by one: `$x\ne0$` with `0` is every real number, `$x>0$` with
`0` is `$x\ge0$`, `$n\ge1$` with `0` is `$n\ge0$`. `none`: one of the points is not of this kind, and may lie in the range. -/
def withPoints (vs : List Codes) (d : MT) (cs : List MT) : Option MT := do
  let index := vs.any Math.isIndexLetter
  let (d', alone) := Math.aloneOf d
  let d' := openPair vs d'
  let mark (m : MT) : MT := if alone then Math.alone m else m
  let isInf (m : MT) : Bool := match m with | .id c | .neg (.id c) => c == w!"\\infty" | _ => false
  let given (b : MT) : Bool := cs.any (sameValue b)
  if cs.isEmpty || (List.range cs.length).any fun i => match cs[i]? with | some c => (cs.drop (i + 1)).any (sameValue c) | none => false then none
  let left (bs : List MT) : Option MT :=
    if index || !cs.all (fun c => bs.any (sameValue c)) then none else
    match bs.filter (!given ·) with
    | [] => some (.id w!"\\mathbb{R}")
    | rest => some (mark (Math.otherThan rest))
  if let some bs := Math.otherThanOf d' then left bs else
  match d' with
  | .app (.id s) [.id r, .finset bs] => if s == w!"\\setminus" && r == w!"\\mathbb{R}" then left bs else none
  | .ival lo hi l r =>
    let (atLo, atHi) := (l && !isInf lo && given lo, r && !isInf hi && given hi)
    if !index then
      if cs.length != (if atLo then 1 else 0) + (if atHi then 1 else 0) then none else
      let (l, r) := (l && !atLo, r && !atHi)
      some (mark (if l || r then .ival lo hi l r else .interval lo hi))
    else (below lo cs).bind fun lo' => if l then none else some (mark (.ival lo' hi l r))
  | .interval lo hi => if index then (below lo cs).map fun lo' => mark (.interval lo' hi) else none
  | _ => none
where
  /-- The numerals `cs` right below the start `lo` of a range of integers: the least of them. -/
  below (lo : MT) (cs : List MT) : Option MT := do
    let .num n := lo | none
    let ks ← cs.mapM fun c => match c with | .num k => some k | _ => none
    if ks.length ≤ n && (List.range ks.length).all (fun i => ks.contains (n - 1 - i)) then some (.num (n - ks.length)) else none

/-- The range `d` of the letters of `p` (`x`, `(x,y)`) as the condition of a row of a display with `cases`. -/
def rangeRow (p d : MT) : Option MT :=
  let isInf (m : MT) : Bool := match m with | .id c | .neg (.id c) => c == w!"\\infty" | _ => false
  let d := (Math.aloneOf d).1
  let values : Option (List MT) := match d with
    | .app (.id _) [.id _, .finset bs] => some bs
    | _ => Math.otherThanOf d
  match values, d with
  | some (b :: bs), _ => some (bs.foldl (fun m b => .land m (.chain p [(.ne, b)])) (.chain p [(.ne, b)]))
  | none, .ival lo hi l r =>
    if isInf lo then (if isInf hi then none else some (.chain p [(if r then .lt else .le, hi)]))
    else if isInf hi then some (.chain p [(if l then .gt else .ge, lo)])
    else some (.chain lo [(if l then .lt else .le, p), (if r then .lt else .le, hi)])
  | none, .interval lo hi => some (.chain lo [(.le, p), (.le, hi)])
  | _, _ => none

/-- A range in front of the rest of the sentence, with the words that say which numbers its letters are: `$x\ne0$`, `real number $x\ne0$`, `nonzero real number $x$`, `integer $n\ge1$`,
`positive integer $n$`. -/
def rangeWords (cs : List Chunk) : Option ((List Codes × MT) × List Chunk) := do
  let ws := cs.takeWhile fun c => match c with | .w _ => true | _ => false
  let (ts, r) ← mathChunk (cs.drop ws.length)
  let ws := ws.filterMap fun c => match c with | .w w => some w | _ => none
  let bound (d : MT) (index : Bool) : Option (List Codes × MT) := do
    let vs ← lettersAlone ts
    if vs.all fun v => Math.isIndexLetter v == index then some (vs, Math.alone d) else none
  let inf : MT := .id w!"\\infty"
  let numbers (ws : List Codes) : Bool := [[w!"real", w!"number"], [w!"real", w!"numbers"], [w!"real"]].contains ws
  let range ← if ws.isEmpty then binderMath ts else
    -- (`for all real numbers $n\ge1$`: `withPoints` takes an `n` for an integer)
    if numbers ws then (binderMath ts).bind fun (vs, d) => if vs.any Math.isIndexLetter then none else some (vs, d) else
    if [[w!"integer"], [w!"integers"]].contains ws then (binderMath ts).bind fun (vs, d) => if vs.all Math.isIndexLetter then some (vs, d) else none else
    match ws with
    | w :: rest =>
      if w == w!"nonzero" && numbers rest then bound (Math.otherThan [.num 0]) false
      else if w == w!"positive" && numbers rest then bound (.ival (.num 0) inf true true) false
      else if w == w!"negative" && numbers rest then bound (.ival (.neg inf) (.num 0) true true) false
      else if w == w!"positive" && [[w!"integer"], [w!"integers"]].contains rest then bound (.ival (.num 1) inf false true) true
      else none
    | [] => none
  some (range, r)

/-- `$f(x)=e$` with letters as arguments, or with a value of them: the symbol, its arguments, and the right side. -/
def valueParts : MT → Option (MT × List MT × MT)
  | .chain (.app h as) [(.eq, e)] | .chain (.app h as) [(.defeq, e)] => some (h, as, e)
  | _ => none

/-- `For $x\ne0$ we set $f(x)=x\sin\frac1x$, and $f(0)=0$.`, `Let $f(x)=\frac1x$ for $x>0$ and $f(0)=0$.`: a function by a formula on a range and by its values at points
that the range leaves out, as a display with `cases` defines it. Not where a point may lie in the range, or one of several functions has no value there. -/
def pointDefsOf (b : Option Bind) (cs : List Chunk) : Option Sent := do
  let (items, ls, r) ← defList 6 cs [] []
  let verbs : List (List Codes) := [[w!"let"], [w!"set"], [w!"put"], [w!"define"], [w!"we", w!"set"], [w!"we", w!"put"], [w!"we", w!"let"], [w!"we", w!"define"]]
  -- `, and $f(0)=0$`, `and let $f(0)=0$`, `, while $f(0)=0$`, `, $f(0)=0$`
  let more (r : List Chunk) : Option (List MT × List Codes × List Chunk) := do
    if isEnd (trailer r) then return ([], [], r)
    let r1 := (punct 44 r).getD r
    let r1 ← [w!"and", w!"while", w!"whereas"].findSome? (fun w => kw [w] r1) <|> if r1.length < r.length then some r1 else none
    defList 6 ((verbs.findSome? (kw · r1)).getD r1) [] []
  -- (`Let $f(0)=0$, and let $f(x)=x\sin\frac1x$ for $x\ne0$.`)
  let (items, ls, r) := match (if b.isSome then none else more r) with
    | some (ms, ls', r') => (items ++ ms, ls ++ ls', r')
    | none => (items, ls, r)
  let isRange (m : MT) : Bool := (rangeBind m).isSome || (boundOf m).isSome
  let ((vs, d), items, ls, r) ← match b with
    | some b => do
      let range ← match b with
        | .every vs d => some (vs, d)
        -- (`For every real number $x\ne0$`)
        | .noun np => (rangeWords np).bind fun (range, r) => if r.isEmpty then some range else none
        | _ => none
      let (ms, ls', r) ← more r
      some (range, items ++ ms, ls ++ ls', r)
    | none => match items.findIdx? isRange with
      -- (`Let $f(x)=\frac1x$, $x>0$, and $f(0)=0$.`)
      | some i => do
        let range ← match (← items[i]?) with
          | m => (match rangeBind m with | some (.every vs d) => some (vs, d) | _ => (boundOf m).map fun (vs, d) => (vs, Math.alone d))
        let (ms, ls', r) ← more r
        some (range, items.take i ++ items.drop (i + 1) ++ ms, ls ++ ls', r)
      | none => do
        let r1 ← [w!"for", w!"if", w!"when", w!"whenever"].findSome? fun w => kw [w] r
        let (range, r2) ← rangeWords (([w!"every", w!"all", w!"each", w!"any"].findSome? fun w => kw [w] r1).getD r1)
        let (ms, ls', r) ← more r2
        some (range, items ++ ms, ls ++ ls', r)
  if !isEnd (trailer r) then none
  let parts ← items.mapM valueParts
  let own (as : List MT) : Bool := as.length == vs.length && (as.zip vs).all fun (a, v) => match a with | .id x => x == v | _ => false
  let (defs, values) := parts.partition fun (_, as, _) => own as
  let p : MT := match vs with | [v] => .id v | _ => .tuple (vs.map .id)
  let point (as : List MT) : MT := match as with | [a] => a | _ => .tuple as
  if defs.isEmpty || values.isEmpty || values.any fun (h, as, v) =>
    as.length != vs.length || !(defs.any fun (g, _) => Math.sameTerm 32 g h) || (v :: as).any fun m => vs.any (MT.mentions · 32 m) then none
  let cond ← rangeRow p (openPair vs (Math.aloneOf d).1)
  let made ← defs.mapM fun (h, as, e) => do
    let mine := values.filter fun (g, _) => Math.sameTerm 32 g h
    let whole ← withPoints vs d (mine.map fun (_, as, _) => point as)
    if (match e with | .cases _ => true | _ => false) || (asDefeq (.chain (.app h as) [(.eq, e)]) matches .chain _ [(.eq, _)]) then none
    some (whole, MT.chain (.app h as) [(.defeq, .cases ((e, cond) :: mine.map fun (_, as, v) => (v, .chain p [(.eq, point as)])))])
  let (whole, _) ← made.head?
  -- (each function has a value at each of the points)
  if !made.all (fun (w, _) => Math.sameTerm 32 w whole) then none
  some (.constDefs (some (.every vs whole)) (made.map (·.2)) ls)

/-- `$h_0=0$` beside `$h_k(t)=k+t$`: a number as the first of several functions is the constant function `$h_0(t)=0$`. -/
def constantFirst (defs : List MT) : MT → MT
  | m@(.chain (.sub (.id h) (.num n)) [(.defeq, c)]) =>
    let args : Option (List MT) := defs.findSome? fun d => match d with
      | .chain (.app (.sub (.id g) (.id _)) as) [(.defeq, _)] => if g == h then some as else none
      | _ => none
    match args with
    | some as => if (Math.numeralOf c).isSome then .chain (.app (.sub (.id h) (.num n)) as) [(.defeq, c)] else m
    | none => m
  | m => m

/-- Whether definitions give one symbol twice, for other arguments: `$f(x)=\frac1{x-a}$` and `$f(a)=0$`. -/
def defsTwice : List MT → Bool
  | [] => false
  | m :: ms => (match valueParts m with
    | some (h, as, _) => ms.any fun n => match valueParts n with
      | some (g, bs, _) => Math.sameTerm 32 g h && !Math.sameTerm 32 (.tuple as) (.tuple bs)
      | none => false
    | none => false) || defsTwice ms

/-- The definitions of `Set DEFS.`, `Define the NAME DISPLAY.`, and `Write DEFS for
$t\in A$.` (the binder after the definitions, as in `For $t\in A$, write DEFS.`). -/
def constDefsOf (b : Option Bind) (cs : List Chunk) : Option Sent := do
  if let some s := pointDefsOf b cs then return s
  -- `the weight`: the name of what the display defines
  let cs := match cs with
    | .w t :: rest =>
      let ws := rest.takeWhile (fun c => match c with | .w _ | .p 45 => true | _ => false)
      if t == w!"the" && ws.length ≤ 6 && (match rest.drop ws.length with | .d .. :: _ | .m _ :: _ => true | _ => false)
      then rest.drop ws.length else cs
    | _ => cs
  let (items, ls, r) ← defList 6 cs [] []
  let inLine : Bool := match (cs.take (cs.length - r.length)).getLast? with | some (.d ..) => false | _ => true
  -- (`let $K\coloneqq\{…\}$ be their contact set`: the name is not read)
  let r := match kw [w!"be", w!"the"] r <|> kw [w!"be", w!"their"] r <|> kw [w!"be", w!"its"] r with
    | some r2 =>
      let ws := r2.takeWhile (fun (c : Chunk) => match c with | .w _ | .p 45 => true | _ => false)
      if !ws.isEmpty && ws.length ≤ 6 && isEnd (r2.drop ws.length) then r2.drop ws.length else r
    | none => r
  -- after `set`, `put`, `define`: `$Q=2^{-\ell}$` defines `Q` (a symbol, or a function of
  -- variables)
  let items := items.map asDefeq
  let items := items.map (constantFirst items)
  -- `b(x)\coloneqq x+1,\qquad x\in[0,1]`: the range of the variables, after the definitions
  let (items, b) := match b, items.reverse with
    | none, last :: defs@(_ :: _) =>
      match rangeBind last <|> boundBehind inLine defs last with
      | some bd => (defs.reverse, some bd)
      | none => (items, b)
    | _, _ => (items, b)
  if items.isEmpty || !items.all isDefeq || defsTwice items then none else
  if isEnd (trailer r) then some (.constDefs b items ls) else
  match b, kw [w!"for"] r with
  | none, some r1 => do
    let (ts, r2) ← mathChunk ((kw [w!"every"] r1).getD r1)
    let (vs, d) ← binderMath ts
    if isEnd r2 then some (.constDefs (some (.every vs d)) items ls) else none
  -- (`Let $f(x)=x^2$, where $x\in A$.`, `Let $a_n=\frac1n$, where $n\ge1$.`: the letters of the symbols. For `where $x>0$`, see `Natural.rangeOfDefs`)
  | none, none => do
    let r1 ← kw [w!"where"] ((punct 44 r).getD r) <|> kw [w!"with"] r
    let (ts, r2) ← mathChunk r1
    let (vs, d) ← binderMath ts
    if isEnd r2 && shownByDefs (inLine && (boundBinder ts).isSome) items vs then some (.constDefs (some (.every vs d)) items ls) else none
  | _, _ => none

/-- `class of [all]`, `set of [all]`. -/
def classOf (cs : List Chunk) : Option (List Chunk) := do
  let r ← kw [w!"class", w!"of"] cs <|> kw [w!"set", w!"of"] cs
  some ((kw [w!"all"] r).getD r)

/-- The subject of a notion of sequences, a sequence written by its terms: `sequence $(x_n)$`, `sequence $(x_n)$ in $A$`, `sequence of real numbers
$(x_n)$`, `$(x_n)$`. -/
def seqSubject (cs : List Chunk) : Option (List Chunk × List Chunk) := do
  let ws := cs.takeWhile fun c => match c with
    | .w v => v == w!"of" || !notionStops.contains v
    | .p 45 => true
    | _ => false
  let .m s :: r := cs.drop ws.length | none
  if !seqParenName s then none
  let plain := (ws ++ [Chunk.m s], r)
  match r with
  | .w p :: .m a :: r' =>
    let states : Bool := match readFormula a with | some (.chain ..) | none => true | _ => false
    if (p == w!"in" || p == w!"of") && !ws.isEmpty && !states then some (ws ++ [.w p, .m a, .m s], r') else some plain
  | _ => some plain

/-- `NOUN $x$`, the noun phrase of a notion's subject with its variable, or `$x$`. -/
def nounVar (cs : List Chunk) : Option (List Chunk × List Chunk) :=
  match seqSubject cs with
  | some found => some found
  | none =>
  let ws := cs.takeWhile (fun c => match c with
    | .w v => !notionStops.contains v
    | .p 45 => true
    | _ => false)
  -- (a letter, also a Greek one: `a real number $\lambda$`)
  let letter : Option (MTok × List Chunk) := match cs.drop ws.length with
    | .m [.id v] :: r => some (.id v, r)
    | .m [.cmd c] :: r => if isLetterName c then some (.cmd c, r) else none
    | _ => none
  if let some (v, r) := letter then
    -- (`a subset $A$ of $X$`, `a point $x$ in $X$`, `a relation $\sim$ on $X$`: the complement
    -- of the noun, after its variable)
    match r with
    -- (`a set $K$ of subsets of $V$`: the noun phrase goes on after the letter, as in `Let $K$
    -- be a set of subsets of $V$.`)
    | .w p :: .w n2 :: .w p2 :: .m [.id x] :: r' =>
      if !ws.isEmpty && p == w!"of" && (p2 == w!"of" || p2 == w!"on") && !notionStops.contains n2 then
        some (ws ++ [.w p, .w n2, .m [v], .w p2, .m [.id x]], r')
      else some (ws ++ [.m [v]], r)
    | .w p :: .m ts :: r' =>
      -- (the object of the complement: a letter, or a formula that names one and states
      -- nothing, `a relation $R$ on $V\times\mathbb{R}$`)
      let object : Bool := match ts with
        | [.id _] => true
        | _ => match readFormula ts with
          | some (.chain _ (_ :: _)) | some (.sig ..) | some (.land ..) | some (.lor ..) | some (.limp ..) | some (.liff ..)
          | some (.lnot _) | some (.quant ..) | none => false
          | some _ => p == w!"on" || p == w!"of"
      if !ws.isEmpty && (p == w!"of" || p == w!"in" || p == w!"on") && object then
        some (ws ++ [.m [v], .w p, .m ts], r')
      else some (ws ++ [.m [v]], r)
    | _ => some (ws ++ [.m [v]], r)
  else
  match cs.drop ws.length with
  -- (`an element $g\in G$`: the variable with its domain)
  | .m ts :: r => match binderMath ts with
    | some ([_], _) => if ws.isEmpty then none else some (ws ++ [.m ts], r)
    -- (`a map $f\colon X\to Y$`: the variable with its signature)
    | _ => match readSig ts with
      | some (.sig (.id _) _ _) => if ws.isEmpty then none else some (ws ++ [.m ts], r)
      | _ => none
  | _ => none

/-- `nounVar` before a verb, with the complement of the noun after its variable (`a set $S$
of real numbers is …`, `a function $f$ on $[0,1]$ is …`): the words and formulas from a
preposition to `is`. -/
def nounVarIs (cs : List Chunk) : Option (List Chunk × List Chunk) := do
  let (np, r) ← nounVar cs
  if (kw [w!"is"] r).isSome then return (np, r)
  match r with
  | .w p :: _ =>
    if ![w!"of", w!"in", w!"on", w!"over", w!"from", w!"with"].contains p then none
    let comp := r.takeWhile fun c => match c with
      | .w w => ![w!"is", w!"are", w!"if", w!"and", w!"or", w!"then", w!"called", w!"that", w!"which", w!"such"].contains w
      | .m _ | .p 45 => true
      | _ => false
    let r' := r.drop comp.length
    if !(comp.length ≤ 6 && (kw [w!"is"] r').isSome) then none
    -- (a complement in words belongs to the noun, and the variable follows it: `set of real
    -- numbers $S$`, as a binder has it; a complement that names another object with a noun
    -- phrase of its own, `of a group $G$`, is not read here)
    if comp.all (fun c => match c with | .w w => w != w!"a" && w != w!"an" && w != w!"the" | .p 45 => true | _ => false) then
      some (np.dropLast ++ comp ++ np.drop (np.length - 1), r')
    else none
  | _ => none

/-- `NAME [(ABBR)]`. -/
def nameAbbr (cs : List Chunk) : Option (List Codes × List Codes × List Chunk) := do
  let (name, r) := nameWords 8 cs []
  -- (`$n$ is odd only if …`: `only` begins the condition, a necessary one, and is not a
  -- word of the name)
  let (name, r) := if name.getLast? == some w!"only" then (name.dropLast, .w w!"only" :: r) else (name, r)
  if name.isEmpty then none else
  match punct 40 r with
  | some r1 => do
    let (abbr, r2) := nameWords 4 r1 []
    let r3 ← punct 41 r2
    if abbr.isEmpty then none else some (name, abbr, r3)
  | none => some (name, [], r)

/-- `for every|all|each $x\in A$`. -/
def forBinder (cs : List Chunk) : Option (Bind × List Chunk) := do
  let r ← kw [w!"for", w!"every"] cs <|> kw [w!"for", w!"all"] cs <|> kw [w!"for", w!"each"] cs
  -- (`for all distinct $x,y\in X$`: different from each other)
  let (distinct, r) := match kw [w!"distinct"] r with | some r' => (true, r') | none => (false, r)
  let (ts, r1) ← mathChunk r
  let (vs, d) ← binderMath ts
  if !distinct then return (.every vs d, r1)
  let [x, y] := vs | none
  some (.many [.every vs d, .ifCond (.chain (.id x) [(.ne, .id y)])], r1)

/-- The clauses of the condition of a notion: `CLAUSE and CLAUSE [and CLAUSE]`, as
`andClauses`, where a clause after `and` may begin with its binders (`$\emptyset\in L$ and for
all $\sigma\in L$ and all $\tau\in P$ with $\tau\subseteq\sigma$ we have $\tau\in L$`): the
conjunction of the clauses, the binders over the clause after them alone. -/
def andClausesQ (cs : List Chunk) : Option (Clause × List Chunk) := do
  let (c, r) ← clause cs <|> everyIsClause cs
  let rec more : Nat → List Chunk → List Clause → List Clause × List Chunk
    | 0, r, acc => (acc.reverse, r)
    | f + 1, r, acc =>
      match (do let r1 ← kw [w!"and"] r; clause r1 <|> everyIsClause r1 <|> quantHyp r1) with
      | some (c', r2) => more f r2 (c' :: acc)
      | none => (acc.reverse, r)
  let (rest, r') := more 4 r []
  some (if rest.isEmpty then c else .both (c :: rest), r')

/-- The condition of a notion: `[, for every $v\in A$,] [the map] M[,] is MONO`, or
`$φ$ [for all $x\in A$]`. -/
def notionCond (cs : List Chunk) : Option NotionCond :=
  let cs := optPunct 44 cs
  (do
    let (bs, r) : List Bind × List Chunk := match forBinder cs with
      | some (b, r') => match punct 44 r' with
        | some r'' => ([b], r'')
        | none => ([], cs)
      | none => ([], cs)
    let r1 := (kw [w!"the", w!"map"] r <|> kw [w!"the", w!"function"] r).getD r
    let (m, r2) ← (display r1).map (fun (m, _, r') => (m, r')) <|> formula r1
    let r3 ← kw [w!"is"] (optPunct 44 r2)
    let (mono, r4) ← monoWord r3
    if !isEnd r4 then none
    -- (`$f$ is nondecreasing` is a clause, as `$f$ is increasing` is)
    match m with
    | .mapsto _ _ | .conj (.mapsto _ _ :: _) => some (NotionCond.mono bs m mono)
    | _ => none) <|>
  (do
    let (φ, r1) ← formula cs
    if isEnd r1 then some (NotionCond.formula φ []) else do
    let (b, r2) ← forBinder r1
    if isEnd r2 then some (NotionCond.formula φ [b]) else none) <|>
  (do
    let (c, r1) ← andClauses cs <|> clause cs
    if isEnd r1 then some (NotionCond.clause c) else none) <|>
  (do
    -- (`$φ$ and for all … we have $ψ$`: a clause after `and` with its binders first)
    let (c, r1) ← andClausesQ cs
    if isEnd r1 then some (NotionCond.clause c) else none)

/-- A verb that the article defines: `We say that [a NOUN] $x$ VERBs [a NOUN] $y$ if COND.`,
`[A NOUN] $x$ is said to VERB [a NOUN] $y$ if COND.`, and without an object. `plain`: without
those words, `[A NOUN] $x$ VERBs [a NOUN] $y$ if COND.`, as a definition states it. -/
def verbDefWith (notionCond : List Chunk → Option NotionCond) (plain : Bool) (cs : List Chunk) : Option Sent := do
  let article (r : List Chunk) := (kw [w!"a"] r <|> kw [w!"an"] r).getD r
  let (weSay, r0) : Bool × List Chunk := match kw [w!"we", w!"say", w!"that"] cs with
    | some r => (true, r)
    | none => (false, cs)
  if plain && weSay then none
  let (np, r1) ← nounVar (article r0)
  let (base, r2) : Bool × List Chunk ← if weSay || plain then some (false, r1) else (kw [w!"is", w!"said", w!"to"] r1).map (true, ·)
  let (ws, r3) ← verbWords r2
  match kw [w!"if"] r3 with
  | some r4 => do
    let cond ← notionCond r4
    some (.defVerb np ws base none cond)
  | none => do
    let (onp, r4) ← nounVar (article r3)
    let r5 ← kw [w!"if"] r4
    let cond ← notionCond r5
    some (.defVerb np ws base (some onp) cond)

/-- The chunks after the complement of a subject where it is said again after the name of its
notion (`A subset $A$ of $X$ is called a blob of $X$ if …`: after `of $X$`): the same
preposition and the same letter as the subject `np` ends with. -/
def ownComplement (np : List Chunk) (r : List Chunk) : Option (List Chunk) :=
  match np.reverse, r with
  | .m ts :: .w p :: _ :: _, .w p' :: .m ts' :: r' => if p == p' && ts == ts' then some r' else none
  | _, _ => none

/-- A notion defined in the text: `We call a NOUN $x$ NAME [(ABBR)] if COND.`,
`[A NOUN] $x$ is called NAME [(ABBR)] if COND.`, `[A NOUN] $x$ is NAME [(ABBR)] if COND.` -/
def notionDefWith (notionCond : List Chunk → Option NotionCond) (cs : List Chunk) : Option Sent :=
  let article (r : List Chunk) := (kw [w!"a"] r <|> kw [w!"an"] r).getD r
  (do
    let r ← kw [w!"we", w!"call"] cs
    let (np, r1) ← nounVar (article r)
    if let some sn := prefixed np r1 then return sn
    let (name, abbr, r2) ← nameAbbr r1
    let r3 ← kw [w!"if"] r2
    withCond true false np name abbr r3) <|>
  (do
    -- (`We say that a NOUN $x$ is NAME if …`)
    let cs := (kw [w!"we", w!"say", w!"that"] cs).getD cs
    let (np, r1) ← nounVarIs (article cs)
    let (named, r2) ← ((kw [w!"is", w!"called"] r1 <|> kw [w!"is", w!"said", w!"to", w!"be"] r1).map (true, ·)) <|>
      ((kw [w!"is"] r1).map (false, ·))
    -- (`is called an involution`: the name of a kind of object)
    let (noun, r2) := match kw [w!"a"] r2 <|> kw [w!"an"] r2 with
      | some r => (true, r)
      | none => (false, r2)
    -- (`is called a NAME of a NOUN $y$ if …`: a notion of the subject and another object)
    let rel : Option Sent := do
      let preps := [w!"of", w!"in", w!"for", w!"on", w!"over", w!"to", w!"with", w!"from", w!"under", w!"at", w!"modulo"]
      let ws := r2.takeWhile fun (c : Chunk) => match c with | .w _ | .p 45 => true | _ => false
      let k ← (List.range ws.length).find? fun i => i > 0 && (match (ws[i]? : Option Chunk) with
        | some (.w w) => preps.contains w
        | _ => false)
      -- (with its hyphens, `sum-free in $B$`)
      let name := (ws.take k).map fun (c : Chunk) => match c with | .w w => w | _ => w!"-"
      let prep ← match (ws[k]? : Option Chunk) with | some (.w w) => some w | _ => none
      let (onp, r3) ← nounVar (article (r2.drop (k + 1)))
      -- (the complement of the subject again, `A relation $\sim$ on $X$ is called a graph on
      -- $X$ if …`: no other object, a notion of the subject as without it; with another object
      -- after it, `… in $G$ from $u$ to $w$ if …`, it is one of the objects)
      if (ownComplement np (r2.drop k)).any fun r => (kw [w!"if"] r).isSome then none
      -- (further objects, `a cut set for $T$ in $G$`)
      let rec others : Nat → List Chunk → List (Codes × List Chunk) → List (Codes × List Chunk) × List Chunk
        | 0, r, acc => (acc.reverse, r)
        | f + 1, r, acc => match r with
          | .w p :: r1 =>
            if !preps.contains p then (acc.reverse, r) else
            match nounVar (article r1) with
            | some (o, r2) => others f r2 ((p, o) :: acc)
            | none => (acc.reverse, r)
          | _ => (acc.reverse, r)
      let (more, r3) := others 4 r3 []
      let r4 ← kw [w!"if"] r3
      let cond ← notionCond r4
      if name.isEmpty then none else some (.defRelNotion np name prep onp cond noun more)
    if let some sn := rel then return sn
    if let some sn := (if noun then none else prefixed np r2) then return sn
    let (name, abbr, r3) ← nameAbbr r2
    let r3 := (ownComplement np r3).getD r3
    let r4 ← kw [w!"if"] r3
    withCond named noun np name abbr r4) <|>
  verbDefWith notionCond false cs
where
  /-- `… $k$-NAME if COND`: a notion of the subject and of the object before its name
  (`A positive integer $n$ is called $k$-smooth if …`, for a letter `k` of the result). -/
  prefixed (np : List Chunk) (r : List Chunk) : Option Sent := do
    let .m [.id k] :: .p 45 :: r1 := r | none
    let (name, abbr, r2) ← nameAbbr r1
    if !abbr.isEmpty then none
    let r3 ← kw [w!"if"] r2
    let cond ← notionCond r3
    some (.defRelNotion np name w!"@prefix" [.m [.id k]] cond false)
  /-- The notion with its condition, or, when the condition is not read, the
  sentence is plainly a definition (`We call`, `is called`) and its subject is a
  noun phrase, the subject alone. -/
  withCond (named noun : Bool) (np : List Chunk) (name abbr : List Codes) (r : List Chunk) : Option Sent :=
    match notionCond r with
    | some cond => some (.defNotion np name abbr cond noun)
    | none =>
      if named && np.length ≥ 2 && (kw [w!"and", w!"only", w!"if"] r).isNone then
        some (.notionSubject np)
      else none

def notionDef (cs : List Chunk) : Option Sent := notionDefWith notionCond cs

/-- A condition on variables, `$c>0$`, `$0<x\le1$`: a chain of order relations (not a
definition, an equation or a membership). -/
def isCondition : MT → Bool
  | .chain _ rs => !rs.isEmpty && rs.all fun (r, _) => r == .lt || r == .le || r == .gt || r == .ge || r == .ne || r == .sim
  | _ => false

/-- The words of a noun phrase before its variable, with the formulas of its modifiers
(`invertible $n\times n$ matrix`, `$k$-regular graph`): a formula before a hyphen, a
product `$m\times n$` before a word, or a number before `times`. -/
def prenominalWords (cs : List Chunk) : List Chunk :=
  let rec go : Nat → List Chunk → List Chunk → List Chunk
    | 0, _, acc => acc.reverse
    | _ + 1, [], acc => acc.reverse
    | f + 1, c :: rest, acc =>
      match c, rest with
      -- (`that is bounded above`: a relative clause after the noun, not its words)
      | .w w, .w i :: _ =>
        -- (with any verb, `that dominates $2$`: a verb that the article defines)
        if (w == w!"that" || w == w!"which") && !acc.isEmpty && i != w!"the" && i != w!"a" && i != w!"an" then acc.reverse
        -- (`in which every vertex has even degree`: a relative clause)
        else if (w == w!"in" || w == w!"for" || w == w!"on") && i == w!"which" then acc.reverse
        else if w == w!"whose" then acc.reverse
        else if w != w!"with" && w != w!"such" then go f rest (c :: acc) else acc.reverse
      | .w w, _ => if w != w!"with" && w != w!"such" then go f rest (c :: acc) else acc.reverse
      | .p 45, _ => go f rest (c :: acc)
      | .m _, .p 45 :: _ => go f rest (c :: acc)
      -- (`$n$ times differentiable function`: a number of times)
      | .m t, .w w :: _ =>
        if t.contains (.cmd w!"times") || w == w!"times" then go f rest (c :: acc) else acc.reverse
      | _, _ => acc.reverse
  go (cs.length + 1) cs []

/-- The letters of a term made of letters and numbers with `+`, `-`, products, quotients and powers; nothing for another term. -/
def termLetters : Nat → MT → Option (List Codes)
  | 0, _ => none
  | f + 1, m => match m with
    | .id n => some [n]
    | .num _ => some []
    | .add x y | .minus x y | .mul x y | .div x y | .frac x y | .sup x y => do some ((← termLetters f x) ++ (← termLetters f y))
    | .neg x => termLetters f x
    | _ => none

/-- `$R>0$ and $h$`, `$a$, $b>1$ and $c$`: names joined by commas and `and`, some of them with
a condition (`$R>0$`: the name, then a comparison), at least one. -/
def condVars (cs : List Chunk) : Option (List (MTok × Option (MT × List MTok)) × List Chunk) := do
  let one (ts : List MTok) : Option (MTok × Option (MT × List MTok)) :=
    match ts with
    | [t@(.id _)] => some (t, none)
    | [t@(.cmd c)] => if isLetterName c then some (t, none) else none
    | _ => do
      let m ← readFormula ts
      let .chain (.id x) [_] := m | none
      if !isCondition m then none
      some (.id x, some (m, ts))
  let (ts, r) ← mathChunk cs
  let first ← one ts
  let rec go : Nat → List (MTok × Option (MT × List MTok)) → List Chunk → Option (List (MTok × Option (MT × List MTok)) × List Chunk)
    | 0, acc, r => some (acc, r)
    | f + 1, acc, r =>
      match (punct 44 r >>= kw [w!"and"]) <|> kw [w!"and"] r <|> punct 44 r with
      | some (.m b :: r2) => do let it ← one b; go f (acc ++ [it]) r2
      | _ => some (acc, r)
  let (items, r') ← go 8 [first] r
  if items.length < 2 || items.all (·.2.isNone) then none
  some (items, r')


/-- An object named with its parts, `$G=(V,E)$`: the name and the names of the parts (each a
letter, or a letter with a subscript), at least two. -/
def presentedParts (ts : List MTok) : Option (List MTok × List (List MTok)) := do
  let .chain x [(.eq, .tuple xs)] ← readFormula ts | none
  if xs.length < 2 then none
  let g ← nameToks x
  let ps ← xs.mapM nameToks
  -- (the names differ: `$x=(x,y)$` names nothing)
  if (g :: ps).eraseDups.length != ps.length + 1 then none
  some (g, ps)

/-- `$x\in A$`, `$c>0$` (a condition), or `$C$ be a|an NP`: the variable of a `let`. -/
def letBinderCore (cs : List Chunk) : Option (Bind × List Chunk) :=
  -- `$f\colon X\to Y$ and $g\colon Y\to Z$ be continuous maps`: several maps, each with a
  -- signature of its own, and each as the words say
  (do
    let rec sigChunks : Nat → List Chunk → List (List MTok) → Option (List (List MTok) × List Chunk)
      | 0, _, _ => none
      | f + 1, cs, acc => do
        let (ts, r) ← mathChunk cs
        let _ ← namesSig ts
        match ((punct 44 r).map fun r1 => (kw [w!"and"] r1).getD r1) <|> kw [w!"and"] r with
        | some r1 => match r1 with
          | .m _ :: _ => sigChunks f r1 (ts :: acc)
          | _ => none
        | none => some ((ts :: acc).reverse, r)
    let (ss, r) ← sigChunks (cs.length + 1) cs []
    if ss.length < 2 then none
    let r1 ← kw [w!"be"] r
    let ws := r1.takeWhile (fun (c : Chunk) => match c with
      | .w w => ![w!"with", w!"such", w!"and", w!"given", w!"defined", w!"a", w!"an", w!"the"].contains w
      | .p 45 => true
      | _ => false)
    if ws.isEmpty then none
    -- (each name of a signature with several, `$f,g\colon X\to Y$`)
    let rec sigNames : List MTok → List MTok → List (List MTok) → List (List MTok)
      | [], cur, acc => (cur.reverse :: acc).reverse
      | t :: rest, cur, acc => if t == .sym 44 then sigNames rest [] (cur.reverse :: acc) else sigNames rest (t :: cur) acc
    let each (ts : List MTok) : List (List MTok) := match ts.findIdx? (· == .sym 58) with
      | some i => (sigNames (ts.take i) [] []).map fun n => n ++ ts.drop i
      | none => [ts]
    let bs := (ss.flatMap each).map fun sg => Bind.noun (ws ++ [.m sg])
    -- (a condition about them after `with`)
    match withConds (r1.drop ws.length) with
    | some (m, r3) => some (.many (bs ++ [.ifCond m]), r3)
    | none => some (.many bs, r1.drop ws.length)) <|>
  -- `$\varphi$ be a homomorphism from $G$ to $H$`, `$f$ and $g$ be continuous maps from $X$ to
  -- $Y$`: the signature in words, `$\varphi\colon G\to H$`
  (do
    -- (the names: `$f$`, `$f,g$`, `$f$ and $g$`, each a letter)
    let namesOf (ts : List MTok) : Option (List MTok) :=
      let ns := ts.filter (· != .sym 44)
      if !ns.isEmpty && ns.length * 2 == ts.length + 1 && (ns.all fun t => match t with
        | .id _ => true
        | .cmd c => isLetterName c
        | _ => false) then some ns else none
    let rec letters : Nat → List Chunk → List MTok → Option (List MTok × List Chunk)
      | 0, _, _ => none
      | f + 1, cs, acc => do
        let (ts, r) ← mathChunk cs
        let ns ← namesOf ts
        match (punct 44 r >>= kw [w!"and"]) <|> kw [w!"and"] r <|> punct 44 r with
        | some r1 => match r1 with
          | .m _ :: _ => letters f r1 (acc ++ ns)
          | _ => none
        | none => some (acc ++ ns, r)
    let (items, r) ← letters (cs.length + 1) cs []
    let r1 ← kw [w!"be"] r
    let r1 := (kw [w!"a"] r1 <|> kw [w!"an"] r1).getD r1
    let ws := r1.takeWhile (fun (c : Chunk) => match c with
      | .w w => ![w!"from", w!"with", w!"such", w!"and", w!"given", w!"defined", w!"a", w!"an", w!"the", w!"of", w!"on", w!"in", w!"to"].contains w
      | .p 45 => true
      | _ => false)
    if ws.isEmpty then none
    let r2 ← kw [w!"from"] (r1.drop ws.length)
    let (a, r3) ← mathChunk r2
    let r4 ← kw [w!"to"] r3 <|> kw [w!"into"] r3
    let (b, r5) ← mathChunk r4
    let bs := items.map fun t => Bind.noun (ws ++ [.m ([t, .sym 58] ++ a ++ [.cmd w!"to"] ++ b)])
    match bs with
    | [b] => some (b, r5)
    | _ => some (.many bs, r5)) <|>
  -- `$\sum_{n=1}^\infty a_n$ be an absolutely convergent series`: the sequence of its terms,
  -- `$(a_n)$ be an absolutely summable sequence` (the series converges where its terms are
  -- summable, from whichever index it starts)
  (do
    let (ts, r) ← mathChunk cs
    let .bigop true n _ (.id inf) (.sub (.id a) (.id n')) ← readFormula ts | none
    if inf != w!"\\infty" || n != n' then none
    let r1 ← kw [w!"be", w!"a"] r <|> kw [w!"be", w!"an"] r
    let (adj, r2) ← ((kw [w!"absolutely", w!"convergent", w!"series"] r1).map fun r => ([w!"absolutely", w!"summable"], r)) <|>
      ((kw [w!"conditionally", w!"convergent", w!"series"] r1).map fun r => ([w!"conditionally", w!"summable"], r)) <|>
      ((kw [w!"convergent", w!"series"] r1).map fun r => ([w!"summable"], r))
    let seq : List MTok := [.sym 40, .id a, .sym 95, .id n, .sym 41]
    some (.noun (adj.map Chunk.w ++ [.w w!"sequence", .m seq]), r2)) <|>
  -- `$ABC$ be a triangle [with …]`: three points (field `planegeometry`), not collinear, the
  -- vertices of a triangle (`\angle A` is its angle at `A`)
  (do
    let (ts, r) ← mathChunk cs
    let [.id a, .id b, .id c] := ts | none
    if !([a, b, c].all fun v => v.length == 1 && (v.head?.all fun k => 65 ≤ k && k ≤ 90)) then none
    let r1 ← kw [w!"be", w!"a", w!"triangle"] r
    let pts := [a, b, c].map fun v => Bind.noun [.w w!"point", .m [.id v]]
    let tri := Bind.ifCond (.app (.id w!"@triangle") [.id a, .id b, .id c])
    match withConds r1 with
    | some (m, r2) => some (.many (pts ++ [tri, .ifCond m]), r2)
    | none => some (.many (pts ++ [tri]), r1)) <|>
  -- `$R>0$ and $h$ be real numbers`: the names, each of the noun, and their conditions
  (do
    let (items, r) ← condVars cs
    let r1 ← kw [w!"be"] r
    let joined : List MTok := (items.map fun (t, _) => [t]).intersperse [MTok.sym 44] |>.flatten
    let (b, r2) ← pluralNoun joined r1
    -- (`$a<b$ and $c$ be integers`: `b` is an integer too, if it is not in force, `Compile.pluralNouns`)
    let own : List Codes := items.filterMap fun (t, _) => match t with | .id v => some v | _ => none
    let chain (x : MTok × Option (MT × List MTok)) : Option (List MTok) := match x.2 with
      | some (.chain _ [(rel, .id v)], ts) => if own.contains v || [w!"e", w!"\\pi", w!"\\infty"].contains v ||
          ![Rel.lt, .le, .gt, .ge, .ne, .dvd, .ndvd, .subset, .supset, .psubset, .psupset].contains rel then none else some ts
      | _ => none
    if own.eraseDups.length != own.length && items.any fun x => (chain x).isSome then none
    -- (`$a<b+1$ and $c$ be integers`: the noun counts for `b` too, unless `b` is in force, `Natural.listObject`)
    let others (x : MTok × Option (MT × List MTok)) : Bool := match x.2 with
      | some (.chain _ [(_, .id _)], _) | none => false
      | some (.chain _ [(_, y)], _) => ((termLetters 32 y).getD []).any fun v => ![w!"e", w!"\\pi", w!"\\infty"].contains v && !own.contains v
      | _ => false
    if items.any others then none
    let withChain (b : Bind) : Bind := match b with
      | .noun np => .noun (np.map fun c => match c with
        | .m [t] => ((items.find? (·.1 == t)).bind chain).elim c Chunk.m
        | _ => c)
      | b => b
    let conds := items.filterMap fun x => if (chain x).isSome then none else x.2.map fun c => Bind.ifCond c.1
    match b with
    | .many bs => some (.many (bs.map withChain ++ conds), r2)
    | b => some (.many (withChain b :: conds), r2)) <|>
  -- `$K\subseteq L\subseteq M$ be fields`: new variables, each an object of the plural noun,
  -- in a chain of inclusions
  (do
    let (ts, r) ← mathChunk cs
    let .chain (.id _) rels ← readFormula ts | none
    if rels.isEmpty || !(rels.all fun (rel, y) => rel == .subset && (match y with | .id _ => true | _ => false)) then none
    let r1 ← kw [w!"be"] r
    -- (the noun's words, before `with` or `such that`)
    let ws := r1.takeWhile fun c => match c with | .w w => w != w!"with" && w != w!"such" | .p 45 => true | _ => false
    let plural := match ws.getLast? with
      | some (.w w) => w.getLast? == some 115
      | _ => false
    if !plural then none
    -- (`… be fields with $[L:K]=2$`: the condition after the inclusions, which it may need)
    let (b, r2) ← pluralNoun ts (r1.take ws.length)
    match withConds (r1.drop ws.length) with
    | some (m, r3) => some (.many ((match b with | .many bs => bs | b => [b]) ++ [.ifCond m]), r3 ++ r2)
    | none => some (b, r2 ++ r1.drop ws.length)) <|>
  (do
    let (ts, r) ← mathChunk cs
    let (vs, d) ← binderMath ts
    -- (`$k\ge3$ be a fixed integer` is a noun phrase, below)
    if (kw [w!"be"] r).isSome then none else
    -- `let $C\in\mathcal C$ with $\rho(C)=r$`: a condition on the variable
    match withConds r with
    | some (m, r') => some (.many [.every vs d, .ifCond m], r')
    | none => some (.every vs d, r)) <|>
  -- `$c>0$ be fixed`
  (do
    let (ts, r) ← mathChunk cs
    let r1 ← kw [w!"be", w!"fixed"] r
    let b ← fixBinder ts
    some (b, r1)) <|>
  -- `$x\in A$ be positive`, `$a\in L$ be algebraic over $K$`: an element of the domain
  -- that is as the words say (the words before the noun `element`, or after it when they
  -- have a formula)
  (do
    let (ts, r) ← mathChunk cs
    -- (`$A\subseteq\mathbb{R}$ be finite and nonempty`: a subset of the domain)
    let (v, i, noun) ← (do
        let (vs, _) ← binderMath ts
        let [v] := vs | none
        let i ← ts.findIdx? (· == .cmd w!"in")
        some (v, i, w!"element")) <|>
      (match ts with
        | .id v :: .cmd c :: _ :: _ => if c == w!"subseteq" || c == w!"subset" then some (v, 1, w!"subset") else none
        | _ => none)
    let r1 ← kw [w!"be"] r
    -- (`$g\in G$ be an involution`: a notion of the article's, one word, of the elements)
    let r1 ← match kw [w!"a"] r1 <|> kw [w!"an"] r1 with
      | some (.w n :: rest) =>
        let ends := match rest with | [] | .p _ :: _ => true | .w w :: _ => w == w!"and" | _ => false
        -- (not of a subset: `$W\subset K$ be a subfield` is a subfield with its domain, below)
        if ends && noun != w!"subset" && ![w!"number", w!"integer", w!"point", w!"element", w!"vector", w!"function", w!"map", w!"prime",
            w!"set", w!"subset", w!"matrix", w!"polynomial", w!"sequence"].contains n then some (.w n :: rest) else none
      | some _ => none
      | none => if (kw [w!"the"] r1).isSome then none else some r1
    let dts := ts.drop (i + 1)
    -- (`and` between adjectives: `finite and nonempty`; not before a new binder, `and let`)
    let rec bodyOf : Nat → List Chunk → List Chunk → List Chunk
      | 0, _, acc => acc.reverse
      | f + 1, cs, acc => match cs with
        | .w w :: rest@(.w n :: _) =>
          if w == w!"and" then (if n == w!"let" || acc.isEmpty then acc.reverse else bodyOf f rest (.w w :: acc))
          else if [w!"with", w!"such", w!"where", w!"then", w!"fixed", w!"arbitrary", w!"given"].contains w then acc.reverse
          else bodyOf f rest (.w w :: acc)
        | .w w :: rest =>
          if [w!"and", w!"with", w!"such", w!"where", w!"then", w!"fixed", w!"arbitrary", w!"given"].contains w then acc.reverse
          else bodyOf f rest (.w w :: acc)
        | .m t :: rest => bodyOf f rest (.m t :: acc)
        | .p 45 :: rest => bodyOf f rest (.p 45 :: acc)
        | _ => acc.reverse
    let body := bodyOf (r1.length + 1) r1 []
    if body.isEmpty then none
    -- (`of finite order`: a phrase after the noun, as one with a formula)
    let hasMath := body.any (fun (c : Chunk) => match c with | .m _ => true | _ => false) ||
      (match body with | .w w :: _ => w == w!"of" | _ => false)
    -- (`finite and nonempty`: adjectives before the noun, without `and`)
    let body' := if hasMath then body else body.filter fun (c : Chunk) => match c with | .w w => w != w!"and" | _ => true
    let np : List Chunk := if hasMath then [.w noun, .m [.id v], .w w!"of", .m dts] ++ body
      else body' ++ [.w noun, .m [.id v], .w w!"of", .m dts]
    some (.noun np, r1.drop body.length)) <|>
  -- `$\varphi,\psi:[0,1]\to\mathbb{R}$ be continuous functions`: each of them is such a
  -- function
  (do
    let (ts, r) ← mathChunk cs
    let i ← ts.findIdx? (· == .sym 58)
    let (names, _, _) ← namesSig ts
    if names.length < 2 then none
    let r1 ← kw [w!"be"] r
    let ws := r1.takeWhile (fun (c : Chunk) => match c with | .w _ | .p 45 => true | _ => false)
    -- (or adjectives without a noun, `$f,g\colon\mathbb{R}\to\mathbb{R}$ be differentiable`)
    let noun := match ws.getLast? with
      | some (.w w) => w == w!"functions" || w == w!"maps"
      | _ => false
    let ws := if noun then ws else ws.takeWhile fun (c : Chunk) => match c with
      | .w w => ![w!"with", w!"such", w!"and", w!"given", w!"defined", w!"a", w!"an", w!"the"].contains w
      | _ => true
    if ws.isEmpty then none
    let adjs := if noun then ws.dropLast else ws
    let rec split : List MTok → List MTok → List (List MTok) → List (List MTok)
      | [], cur, acc => (cur.reverse :: acc).reverse
      | t :: rest, cur, acc => if t == .sym 44 then split rest [] (cur.reverse :: acc) else split rest (t :: cur) acc
    let sigs := (split (ts.take i) [] []).map fun n => n ++ ts.drop i
    let bs := sigs.map fun sg => Bind.noun (adjs ++ [.w w!"map", .m sg])
    -- (a condition about them after `with`: `… be continuous with $f\le g$`)
    match withConds (r1.drop ws.length) with
    | some (m, r3) => some (.many (bs ++ [.ifCond m]), r3)
    | none => some (.many bs, r1.drop ws.length)) <|>
  -- `$u:A\to B$ [be a map|function|field]`: a map of its signature
  (do
    let (ts, r) ← mathChunk cs
    let _ ← readSig ts
    let r' := (kw [w!"be", w!"a", w!"map"] r <|> kw [w!"be", w!"a", w!"function"] r <|>
      kw [w!"be", w!"a", w!"field"] r <|> kw [w!"be", w!"a", w!"vector", w!"field"] r).getD r
    -- `$c:[0,1]^2\to\mathbb{R}$ be a continuous function`: adjectives of the vocabulary
    -- before the noun
    let adj : Option (List Chunk × List Chunk) := do
      let r1 ← kw [w!"be", w!"a"] r <|> kw [w!"be", w!"an"] r
      let ws := r1.takeWhile (fun (c : Chunk) => match c with
        | .w w => w != w!"with" && w != w!"without" && w != w!"such" | .p 45 => true | _ => false)
      if ws.length < 2 then none
      match ws.getLast? with
      | some (.w w) => if w == w!"function" || w == w!"map" then some (ws.dropLast, r1.drop ws.length) else none
      | _ => none
    -- (conditions after it, `with $f'(x)=0$ for all $x$`, as for any noun)
    -- (`such that` with a formula only: a clause is a hypothesis of its own, `partsOf`)
    let postOf (r2 : List Chunk) : List Chunk :=
      let upTo := r2.takeWhile (fun c => match c with | .p 44 | .p 46 => false | _ => true)
      match r2 with
      | .w w :: _ =>
        if w == w!"with" || w == w!"without" then upTo
        else match r2 with
          | .w _ :: .w t :: .m _ :: rest =>
            if w == w!"such" && t == w!"that" && (match rest with | [] | .p _ :: _ => true | .w f :: _ => f == w!"for" | _ => false)
            then upTo else []
          | _ => []
      | _ => []
    -- `$f\colon[0,1]\to\mathbb{R}$ be continuous [with …]`: adjectives without a noun, of the map
    let bare : Option (List Chunk × List Chunk) := do
      let r1 ← kw [w!"be"] r
      if (kw [w!"a"] r1).isSome || (kw [w!"an"] r1).isSome || (kw [w!"the"] r1).isSome then none
      -- (`and` between adjectives, `continuous and nonnegative`; not before another binder or a
      -- hypothesis, `and let`, `and suppose`)
      let rec words : Nat → List Chunk → List Chunk → List Chunk
        | 0, _, acc => acc.reverse
        | f + 1, cs, acc => match cs with
          | .w w :: rest =>
            if w == w!"with" || w == w!"such" || w == w!"given" || w == w!"defined" then acc.reverse
            else if w == w!"and" then
              match rest with
              | .w n :: _ =>
                if acc.isEmpty || [w!"let", w!"suppose", w!"assume", w!"that", w!"with", w!"such", w!"for"].contains n then acc.reverse
                else words f rest (.w w :: acc)
              | _ => acc.reverse
            else words f rest (.w w :: acc)
          | .p 45 :: rest => words f rest (.p 45 :: acc)
          | _ => acc.reverse
      let ws := words (r1.length + 1) r1 []
      if ws.isEmpty then none
      -- (the adjectives before the noun, without `and`)
      some (ws.filter (fun (c : Chunk) => match c with | .w w => w != w!"and" | _ => true), r1.drop ws.length)
    let adj := adj <|> bare
    match adj with
    | some (adjs, r2) => let post := postOf r2; some (.noun (adjs ++ [.w w!"map", .m ts] ++ post), r2.drop post.length)
    | none =>
      -- `$\varphi\colon G\to H$ be a homomorphism`: another noun of maps, with the signature
      let other : Option (List Chunk × List Chunk) := do
        if r'.length != r.length then none
        let r1 ← kw [w!"be", w!"a"] r <|> kw [w!"be", w!"an"] r
        let ws := r1.takeWhile (fun (c : Chunk) => match c with
          | .w w => w != w!"with" && w != w!"without" && w != w!"such" | .p 45 => true | _ => false)
        if ws.isEmpty then none
        some (ws, r1.drop ws.length)
      match other with
      | some (ws, r2) => let post := postOf r2; some (.noun (ws ++ [.m ts] ++ post), r2.drop post.length)
      | none => let post := postOf r'; some (.noun ([.w w!"map", .m ts] ++ post), r'.drop post.length)) <|>
  -- `$c>0$`: a condition, assumed like a binder
  (do
    let (ts, r) ← mathChunk cs
    let m ← readFormula ts
    if (kw [w!"be"] r).isSome then none else
    if isCondition m then some (.ifCond m, r) else none) <|>
  -- `$L/K$ be a [finite] field extension`: the field `K`, and `L` an extension of it
  (do
    let (ts, r) ← mathChunk cs
    let [.id l, .sym 47, .id k] := ts | none
    let r1 ← kw [w!"be", w!"a"] r <|> kw [w!"be", w!"an"] r
    let ws := r1.takeWhile (fun (c : Chunk) => match c with
      | .w w => w != w!"with" && w != w!"such" && w != w!"and" | .p 45 => true | _ => false)
    match ws.getLast? with
    | some (.w e) => if e != w!"extension" then none
    | _ => none
    some (.many [.noun [.w w!"field", .m [.id k]], .noun (ws ++ [.m [.id l], .w w!"of", .m [.id k]])], r1.drop ws.length)) <|>
  -- `$a<b$ be real numbers`: the variables of the chain, each of the noun, and the chain
  (do
    let (ts, r) ← mathChunk cs
    let r1 ← kw [w!"be"] r
    let m ← readFormula ts
    let .chain (.id x) rest := m | none
    -- (`$n\ge k\ge0$ be integers`: numbers in the chain are bounds)
    let ys ← rest.mapM fun (_, y) => match y with
      | .id y => some (some y)
      | .num _ => some none
      | _ => none
    if (ys.filterMap id).isEmpty then none
    -- (`$\pi<x<y$ be real numbers`, `$x>y>e$ be real numbers`)
    let words := (r1.takeWhile fun c => match c with | .w w => w != w!"with" && w != w!"such" | .p 45 => true | _ => false).filterMap fun c => match c with | .w w => some w | _ => none
    let consts := chainConstants words (some x :: ys)
    let names := (x :: ys.filterMap id).filter (!consts.contains ·)
    if names.isEmpty || (names.length < 2 && !consts.isEmpty) then none
    let joined : List MTok := (names.map fun n => [MTok.id n]).intersperse [MTok.sym 44] |>.flatten
    let (b, r2) ← pluralNoun joined r1
    match b with
    | .many bs => some (.many (bs ++ [.ifCond m]), r2)
    | b => some (.many [b, .ifCond m], r2)) <|>
  -- `$a,b$ be positive integers`, `$a$ and $b$ be positive integers`,
  -- `$x_1,\ldots,x_n$ be real numbers [with $φ$]`
  (do
    let (ts, r) ← joinedVars cs
    let r1 ← kw [w!"be"] r
    pluralNoun ts r1) <|>
  (do
    let (ts, r) ← mathChunk cs
    let v ← match ts with
      | [.id v] => some [MTok.id v]
      | [.cmd n] => some [MTok.cmd n]
      | _ => match hatName ts, binderMath ts with
        | some (_, []), _ => some ts
        -- `Let $k\ge3$ be a [fixed] integer.`
        | _, some ([_], _) => some ts
        -- `Let $n_0$ be a positive integer.`
        | _, _ => if subName ts then some ts else none
    let r0 ← kw [w!"be", w!"a"] r <|> kw [w!"be", w!"an"] r
    -- (`a $k$-regular graph`, `an $n\times n$ matrix`: a formula before the noun, the
    -- argument of a modifier of the vocabulary)
    let lead : List Chunk := match r0 with
      | .m t :: .p 45 :: .w _ :: _ => [.m t, .p 45]
      -- (`a $T_4$ space`: a letter with an index that is a modifier of the vocabulary)
      | .m t :: .w _ :: _ =>
        if t.contains (.cmd w!"times") || (subName t && match t.head? with | some (.id [c]) => 65 ≤ c && c ≤ 90 | _ => false)
        then [.m t] else []
      -- (`a compact $T_4$ space`: words before it)
      | .w a :: .m t :: .w _ :: _ =>
        if subName t && (match t.head? with | some (.id [c]) => 65 ≤ c && c ≤ 90 | _ => false)
        then [.w a, .m t] else []
      | _ => []
    let r1 := r0.drop lead.length
    -- (`… be an integer and let $x_1,\ldots,x_n$ be …`, `… and $\lambda>0$`: the next binder)
    let cut := (r1.zipIdx.find? fun (c, i) => match c, r1[i + 1]? with
      | .w w, some (.w w') => w == w!"and" && w' == w!"let"
      | .w w, some (.m _) => w == w!"and"
      | _, _ => false).map (·.2)
    let ws := prenominalWords (r1.take (cut.getD r1.length))
    -- a noun that ends in a fixed formula: `probability distribution on $\mathbb{N}_0$`
    let tail := match r1.drop ws.length with
      | .m t :: _ =>
        match ws.getLast? with
        | some (.w w) => if w == w!"on" || w == w!"in" || w == w!"over" then [Chunk.m t] else []
        | _ => []
      | _ => []
    -- words and conditions after the formula (`with zero mean`), up to a comma or the end
    let rest := r1.drop (ws.length + tail.length)
    let opensPost := match rest with
      | .w w :: _ => w == w!"with" || w == w!"of" || w == w!"such" || w == w!"that" || w == w!"which"
      | _ => false
    -- (up to a comma or the end, not into the next binder `and let`)
    let upToNext (cs : List Chunk) : List Chunk :=
      -- (or `and $(b_n)$ a sequence with …`: the next binder, with `be` left out)
      let k := (cs.zipIdx.find? fun (c, i) => match c, cs[i + 1]?, cs[i + 2]? with
        | .w a, some (.w l), _ => a == w!"and" && l == w!"let"
        | .w a, some (.m _), some (.w d) => a == w!"and" && (d == w!"a" || d == w!"an")
        | _, _, _ => false).map (·.2)
      (cs.take (k.getD cs.length)).takeWhile (fun c => match c with | .p 44 | .p 46 => false | _ => true)
    let post := if tail.isEmpty && !opensPost then [] else upToNext rest
    if ws.isEmpty then none else
    -- `a graph on $n$ vertices`, `a polynomial of degree $n$`: a phrase with a number after
    -- the noun (a modifier of the vocabulary with an argument), not a noun ending in a fixed
    -- formula; the variable follows the noun
    let simple (t : List MTok) : Bool := (!t.isEmpty && t.all fun x => match x with
      | .id n => n.length == 1 | .digit _ => true | .sym c => c == 43 || c == 45 | _ => false) ||
      (match t with | [.cmd _] => true | _ => false)
    -- (`a cut set for $T$ in $G$`: a noun with its objects, letters and terms, not a range `for $i\in I$`)
    let forObject : Bool := match ws.getLast?, r1.drop ws.length with
      | some (.w p), .m t :: _ => p == w!"for" && !t.any fun x => (Math.relOf x).isSome || x == .sym 44
      | _, _ => false
    let preps := [w!"on", w!"of", w!"in", w!"over", w!"to", w!"from", w!"modulo", w!"at", w!"by", w!"containing"] ++ (if forObject then [w!"for"] else [])
    -- (a word on `-ing` before the formula takes it as its object, as `containing` does: `a
    -- real number dominating $2$`, a verb that the article defines)
    let lastPrep := (ws.zipIdx.filter fun (c, i) => match c with
      | .w w => preps.contains w || (i + 1 == ws.length && w.length > 4 && w.drop (w.length - 3) == w!"ing")
      | _ => false).getLast?
    -- (`an integer greater than [or equal to] $1$`: the variable before the comparison)
    let cmpAt : Option (Chunk × Nat) := (ws.zipIdx.find? fun (c, i) => match c, ws[i + 1]? with
      | .w w, some (.w t) => t == w!"than" && [w!"greater", w!"less", w!"larger", w!"smaller"].contains w
      | _, _ => false)
    -- (`an integer coprime to $n$`: the variable before the adjective)
    let objAt : Option (Chunk × Nat) := if lastPrep.isNone then none else (objectAt ws).map fun i => (.p 45, i)
    let argPhrase : Option (List Chunk × List Chunk) := match cmpAt <|> objAt <|> lastPrep, r1.drop ws.length with
      | some (_, i), .m t :: more =>
        -- (after `on` or `in`, a formula that is not a number may end the noun: `on $\mathbb{N}_0$`; not where the phrase goes on
        -- with another object, `a path in $G\setminus F$ from $u$ to $w$`)
        let goesOn : Bool := match more with
          | .w p :: .m _ :: _ => p == w!"from" || p == w!"to" || p == w!"between"
          | _ => false
        if i == 0 || (!tail.isEmpty && !simple t && !goesOn) then none else
        -- (`equidistant from $A$ and $B$`: two objects after `from`)
        let two : List Chunk := match ws[i]?, more with
          | some (.w p), .w a :: .m u :: _ => if p == w!"from" && a == w!"and" && simple u then [.w a, .m u] else []
          | _, _ => []
        let more := more.drop two.length
        -- (`on $n$ vertices`: words after the number; `of degree $n$`: none; `congruent to $1$
        -- modulo $4$`: a further formula after a preposition)
        let rec afterOf : Nat → List Chunk → List Chunk → List Chunk
          | 0, _, acc => acc.reverse
          | f + 1, cs, acc => match cs with
            | .w w :: rest =>
              if [w!"with", w!"of", w!"such", w!"and", w!"satisfying", w!"that", w!"which", w!"whose", w!"where"].contains w then acc.reverse
              else afterOf f rest (.w w :: acc)
            | .m u :: rest => match acc with
              | .w p :: _ => if [w!"modulo", w!"to", w!"by", w!"from", w!"over", w!"at", w!"containing", w!"in"].contains p then afterOf f rest (.m u :: acc) else acc.reverse
              | _ => acc.reverse
            | _ => acc.reverse
        let after1 := afterOf (more.length + 1) more []
        -- (not a dangling preposition before what follows)
        let after1 := match after1.getLast? with
          | some (.w p) => if [w!"modulo", w!"to", w!"by", w!"from", w!"over", w!"at", w!"containing", w!"in"].contains p && after1.any (fun c => match c with | .m _ => true | _ => false) then after1.dropLast else after1
          | _ => after1
        let after := two ++ after1
        some (ws.take i ++ [.m v] ++ ws.drop i ++ [.m t] ++ after, more.drop after1.length)
      | _, _ => none
    -- (`a module over $R$ and a Lie ring module over $L$`: a second noun over another letter,
    -- to the end of the binder, is part of the phrase; the reader of nouns of types takes it
    -- as a second structure of the type)
    let argPhrase : Option (List Chunk × List Chunk) := argPhrase.map fun (np, rest') =>
      match lastPrep, rest' with
      | some (.w p, _), .w a :: .w d :: r =>
        if p != w!"over" || a != w!"and" || !(d == w!"a" || d == w!"an") then (np, rest') else
        let ws2 := r.takeWhile fun (c : Chunk) => match c with
          | .w w => ![w!"over", w!"let", w!"and", w!"with", w!"such", w!"that", w!"which", w!"of", w!"be"].contains w
          | .p 45 => true
          | _ => false
        match r.drop ws2.length with
        | .w o :: .m [.id k] :: r3 =>
          let ends : Bool := match r3 with
            | [] | .p _ :: _ => true
            | .w x :: .w l :: _ => x == w!"and" && l == w!"let"
            | _ => false
          if o == w!"over" && !ws2.isEmpty && ends then
            (np ++ [.w a, .w d] ++ ws2 ++ [.w o, .m [.id k]], r3) else (np, rest')
        | _ => (np, rest')
      | _, _ => (np, rest')
    match argPhrase with
    | some (np, rest') =>
      -- (conditions after it, `with $φ$`, as for any noun)
      -- (and another phrase of the noun, `a vector space over $K$ of dimension $3$`)
      let post' := match rest' with
        | .w w :: _ => if w == w!"with" || w == w!"such" || w == w!"of" || w == w!"that" || w == w!"which" then
            rest'.takeWhile (fun c => match c with | .p 44 | .p 46 => false | _ => true) else []
        | _ => []
      some (.noun (lead ++ np ++ post'), rest'.drop post'.length)
    | none => some (.noun (lead ++ ws ++ tail ++ [.m v] ++ post), rest.drop post.length)) <|>
  -- `$M$ be the midpoint of $A$ and $B$`: the value of a notion of the vocabulary with its
  -- arguments (the noun phrase `@the midpoint of $A$ and $B$ $M$`)
  (do
    let (v, r) ← mathChunk cs
    if !(match v with | [.id _] | [.cmd _] => true | _ => subName v) then none
    -- (`be @the`: `be the`, `denote the` or `denote` of a sentence that has no other
    -- reading, see `letTheSent`)
    let r1 ← kw [w!"be", w!"@the"] r
    let phrase := r1.takeWhile (fun c => match c with | .p 44 | .p 46 => false | _ => true)
    let cutAt := (phrase.zipIdx.find? fun (c, i) => match c, phrase[i + 1]? with
      | .w a, some (.w l) => a == w!"and" && l == w!"let"
      | _, _ => false).map (·.2)
    let phrase := phrase.take (cutAt.getD phrase.length)
    if phrase.isEmpty then none
    some (.noun ([.w w!"@the"] ++ phrase ++ [.m v]), r1.drop phrase.length)) <|>
  -- `Let $f$ be continuous on $[a,b]$.`, `Let $x$ be positive.`: words without a noun (the
  -- object is of the one kind of the vocabulary that the words fit, `@some`)
  (do
    -- (the variables: `$f$`, `$f$ and $g$`, `$f$, $g$ and $h$`, `$f,g$`)
    let isVar (v : List MTok) : Bool := match v with | [.id _] | [.cmd _] => true | _ => subName v
    let rec names : Nat → List Chunk → List (List MTok) → Option (List (List MTok) × List Chunk)
      | 0, _, _ => none
      | f + 1, .m v :: .p 44 :: rest@(.m _ :: _), acc => names f rest (acc ++ [v])
      | f + 1, .m v :: .p 44 :: .w a :: rest@(.m _ :: _), acc => if a == w!"and" then names f rest (acc ++ [v]) else none
      | f + 1, .m v :: .w a :: rest@(.m _ :: _), acc => if a == w!"and" then names f rest (acc ++ [v]) else none
      | _ + 1, .m v :: rest, acc =>
        -- (`$f,g$`: the names of one formula)
        let parts := (v.splitOn (MTok.sym 44)).filter (!·.isEmpty)
        some (acc ++ (if parts.length > 1 then parts else [v]), rest)
      | _, _, _ => none
    let (vs, r) ← names (cs.length + 1) cs []
    if vs.isEmpty || !vs.all isVar then none
    let r1 ← kw [w!"be"] r
    let .w first :: _ := r1 | none
    if [w!"a", w!"an", w!"the", w!"@the", w!"equal", w!"given", w!"as", w!"such", w!"in", w!"of", w!"defined",
        w!"called", w!"chosen", w!"fixed", w!"any", w!"some", w!"arbitrary", w!"either", w!"both", w!"one", w!"two"].contains first then none
    let phrase := r1.takeWhile (fun c => match c with | .p 44 | .p 46 => false | _ => true)
    let cutAt := (phrase.zipIdx.find? fun (c, i) => match c, phrase[i + 1]? with
      | .w a, some (.w l) => a == w!"and" && l == w!"let"
      | _, _ => false).map (·.2)
    let phrase := phrase.take (cutAt.getD phrase.length)
    if phrase.isEmpty then none
    match vs with
    | [v] => some (.noun ([.w w!"@some", .m v] ++ phrase), r1.drop phrase.length)
    | _ => some (.many (vs.map fun v => .noun ([.w w!"@some", .m v] ++ phrase)), r1.drop phrase.length))

/-- `a_n`, `a_{n}` at the start of a formula (`$a_n$`, `$a_n\colon V\to V$`): the name, the
index, and the formula with the name alone. -/
def familyVar (ts : List MTok) : Option (Codes × Codes × List MTok) :=
  let name (t : MTok) : Option Codes := match t with
    | .id a => some a
    | .cmd c => if isLetterName c then some (Math.cmdKey c) else none
    | _ => none
  match ts with
  | t :: .sym 95 :: .lb :: .id n :: .rb :: more => (name t).map (·, n, t :: more)
  | t :: .sym 95 :: .id n :: more => (name t).map (·, n, t :: more)
  | _ => none

/-- The formulas of `cs` with the name `a` alone where they have `a_n`: one member of the
family, as the phrase that says what each member is names it. -/
def unIndex (a n : Codes) (cs : List Chunk) : List Chunk :=
  let isName (t : MTok) : Bool := match t with
    | .id b => b == a
    | .cmd c => 92 :: c == a
    | _ => false
  let rec go : Nat → List MTok → List MTok
    | 0, ts => ts
    | _, [] => []
    | f + 1, t :: rest =>
      if isName t then
        match rest with
        | .sym 95 :: .lb :: .id m :: .rb :: more => if m == n then t :: go f more else t :: go f rest
        | .sym 95 :: .id m :: more => if m == n then t :: go f more else t :: go f rest
        | _ => t :: go f rest
      else t :: go f rest
  cs.map fun c => match c with
    | .m ts => .m (go (ts.length + 1) ts)
    | c => c

/-- A binder of a `let` (`letBinderCore`); and a morphism with its ends, followed by the category
that they are in (`$f\colon X\to Y$ be a morphism in $C$`, `$f$ be an isomorphism from $X$ to $Y$ in
$C$`): `in $C$` belongs to its noun phrase. -/
def letBinderIn (cs : List Chunk) : Option (Bind × List Chunk) :=
  let kinds := [w!"morphism", w!"morphisms", w!"isomorphism", w!"isomorphisms", w!"monomorphism",
    w!"monomorphisms", w!"epimorphism", w!"epimorphisms"]
  let takes : Bind → Bool := fun b => match b with
    | .noun np => np.any (fun (c : Chunk) => match c with | .w w => kinds.contains w | _ => false) &&
        (match np.getLast? with | some (.m ts) => ts.contains (.cmd w!"to") | _ => false)
    | _ => false
  match letBinderCore cs with
  | some (b, .w i :: .m c :: r) =>
    if i != w!"in" then some (b, .w i :: .m c :: r) else
    match b with
    | .noun np => if takes b then some (.noun (np ++ [.w i, .m c]), r) else some (b, .w i :: .m c :: r)
    | .many bs =>
      if bs.all takes then
        some (.many (bs.map fun b => match b with | .noun np => .noun (np ++ [.w i, .m c]) | b => b), r)
      else some (b, .w i :: .m c :: r)
    | b => some (b, .w i :: .m c :: r)
  -- (a signature is put after all the words, `in` among them)
  | some (.noun np, .m c :: r) =>
    match np.reverse with
    | .m ts :: .w i :: pre =>
      let np' := pre.reverse ++ [.m ts]
      if i == w!"in" && takes (.noun np') then some (.noun (np' ++ [.w i, .m c]), r) else some (.noun np, .m c :: r)
    | _ => some (.noun np, .m c :: r)
  | r => r

/-- A binder of a `let` (`letBinderCore`). `$G=(V,E)$ be a graph`: the object `G` as
`$G$ be a graph`, then its parts, which the vocabulary names for the objects of the noun
(the noun phrase `@parts $G$ $V$ $E$`: `V` is the vertex set of `G` and `E` its edge set). -/
def letBinder (cs : List Chunk) : Option (Bind × List Chunk) :=
  match cs with
  | .m ts :: rest =>
    match presentedParts ts with
    | some (g, ps) => do
      let (b, r) ← letBinderCore (.m g :: rest)
      let parts := Bind.noun (.w w!"@parts" :: .m g :: ps.map Chunk.m)
      match b with
      | .many bs => some (.many (bs ++ [parts]), r)
      | .noun np => some (.many [.noun np, parts], r)
      | _ => none
    | none =>
      -- `$c\neq0$ be an integer`, `$x\ne a$ be a point of $X$`: the variable, as `$c$ be an
      -- integer`, and the condition (a bound `$c>0$` is a domain, `binderMath`; `\neq` is none)
      match readFormula ts, kw [w!"be"] rest with
      | some (.chain (.id x) [(.ne, b)]), some _ =>
        match letBinderCore (.m [.id x] :: rest) with
        | some (.noun np, r) => some (.many [.noun np, .ifCond (.chain (.id x) [(.ne, b)])], r)
        | _ => letBinderCore cs
      | _, _ => letBinderIn cs
  | _ => letBinderCore cs

/-- Further variables and definitions of a `let`: `, and let $u\in A$`, `and $v\in B$`,
`, and let $X\coloneqq e$`, `, $Y\coloneqq f$ and $Z\coloneqq g$`. -/
def letMore : Nat → List Chunk → List Bind → List MT → Option (List Bind × List MT × List Chunk)
  | 0, cs, bs, ds => some (bs.reverse, ds.reverse, cs)
  | f + 1, cs, bs, ds =>
    -- `Let $a$ and $b$ be integers, not both zero`: one of them is not `0`
    let notAll : Option (List Chunk × Bind) := do
      let r ← (punct 44 cs >>= kw [w!"not", w!"both", w!"zero"]) <|> (punct 44 cs >>= kw [w!"not", w!"all", w!"zero"])
      let .many nbs ← bs.head? | none
      let vs := nbs.filterMap fun b => match b with
        | .noun np => np.reverse.findSome? fun c => match c with | .m [.id v] => some v | _ => none
        | _ => none
      if vs.length < 2 || vs.length != nbs.length then none
      let ne (v : Codes) : MT := .chain (.id v) [(.ne, .num 0)]
      let v0 ← vs.head?
      some (r, .ifCond ((vs.drop 1).foldl (fun acc v => MT.lor acc (ne v)) (ne v0)))
    if let some (r, b) := notAll then letMore f r (b :: bs) ds else
    let next := (punct 44 cs >>= kw [w!"and", w!"let"]) <|> (punct 44 cs >>= kw [w!"and"]) <|>
      (punct 44 cs >>= kw [w!"let"]) <|> kw [w!"and", w!"let"] cs <|> kw [w!"and"] cs <|> punct 44 cs
    match next with
    | none => some (bs.reverse, ds.reverse, cs)
    | some r =>
      -- (`Let $R$ be a ring and $I$ an ideal of $R$`: `be` left out)
      let elided : Option (Bind × List Chunk) := match r with
        | .m v :: .w a :: rest =>
          if a == w!"a" || a == w!"an" then letBinder (.m v :: .w w!"be" :: .w a :: rest)
          -- (`and $a\in K$ nonzero`: an element of the domain with adjectives)
          else if v.contains (.cmd w!"in") && ![w!"be", w!"with", w!"such", w!"and", w!"satisfying", w!"where", w!"for",
              w!"then", w!"is", w!"are", w!"if"].contains a then letBinder (.m v :: .w w!"be" :: .w a :: rest)
          -- (`and $I,J$ ideals of $R$`: several names, then the plural noun with its words)
          else if v.contains (.sym 44) && !v.contains (.cmd w!"in") && a.getLast? == some 115 &&
              ![w!"is", w!"as", w!"was", w!"has", w!"this", w!"thus"].contains a then
            letBinder (.m v :: .w w!"be" :: .w a :: rest)
          else none
        | _ => none
      -- (the elided `be` first: `and $T\colon V\to V$ a linear map` is no signature binder
      -- followed by words)
      match elided <|> letBinder r with
      | some (b, r') => letMore f r' (b :: bs) ds
      | none =>
        match formula r with
        | some (m, r') =>
          -- (`let $K\coloneqq\{…\}$ be their contact set`: the name is not read)
          let r' := match kw [w!"be", w!"the"] r' <|> kw [w!"be", w!"their"] r' <|> kw [w!"be", w!"its"] r' with
            | some r2 =>
              let ws := r2.takeWhile (fun (c : Chunk) => match c with | .w _ | .p 45 => true | _ => false)
              if !ws.isEmpty && ws.length ≤ 6 && (match r2.drop ws.length with
                  | .p 46 :: _ | .p 44 :: _ | [] => true | _ => false) then r2.drop ws.length else r'
            | none => r'
          match m with
          | .chain _ ((.defeq, _) :: _) => letMore f r' bs (m :: ds)
          | _ => some (bs.reverse, ds.reverse, cs)
        | none => some (bs.reverse, ds.reverse, cs)

/-- The labels of a list written in the running text, in their order: `(i)`, `(ii)`, …, `(a)`, `(b)`, … and `(1)`, `(2)`, … -/
def inlineLabels : List (List Codes) :=
  [[w!"i", w!"ii", w!"iii", w!"iv", w!"v", w!"vi", w!"vii", w!"viii", w!"ix", w!"x", w!"xi", w!"xii", w!"xiii", w!"xiv", w!"xv", w!"xvi", w!"xvii",
    w!"xviii", w!"xix", w!"xx"],
   [w!"a", w!"b", w!"c", w!"d", w!"e", w!"f", w!"g", w!"h", w!"i", w!"j", w!"k", w!"l", w!"m", w!"n", w!"o", w!"p", w!"q", w!"r", w!"s", w!"t"],
   [w!"1", w!"2", w!"3", w!"4", w!"5", w!"6", w!"7", w!"8", w!"9", w!"10", w!"11", w!"12", w!"13", w!"14", w!"15", w!"16", w!"17", w!"18", w!"19",
    w!"20"]]

/-- A list written in the running text after a colon (`The following are equivalent: (i)
$φ$; (ii) $ψ$.`, `Then the following hold: (a) …, (b) ….`): the sentence with the markers of
a list in place of its labels, as `\begin{enumerate} \item … \end{enumerate}` writes it. The
first label stands right after the colon, and the labels follow in their order, at least
two; any other `(i)` is text. -/
def inlineList (cs : List Chunk) : Option (List Chunk) := do
  let k ← cs.findIdx? fun c => match c with | .p 58 => true | _ => false
  let rest := cs.drop (k + 1)
  let labels ← inlineLabels.find? fun ls => match rest with
    | .p 40 :: .w l :: .p 41 :: _ => ls.head? == some l
    | _ => false
  let rec go : Nat → List Codes → Nat → List Chunk → List Chunk → Option (List Chunk)
    | 0, _, _, _, _ => none
    | _ + 1, _, n, [.p 46], acc => if n ≥ 2 then some (acc.reverse ++ [.x, .p 46]) else none
    | _ + 1, _, _, [], _ => none
    | f + 1, ls, n, c :: r, acc =>
      match ls, c, r with
      | l :: ls', .p 40, .w l' :: .p 41 :: r' => if l == l' then go f ls' (n + 1) r' (.x :: acc) else go f ls n r (c :: acc)
      | _, _, _ => go f ls n r (c :: acc)
  let items ← go (rest.length + 1) labels 0 rest []
  some (cs.take (k + 1) ++ [.x] ++ items)

/-- The chunks between the markers of a list (`\begin{enumerate}`, `\item`, `\end`). -/
def listItems : List Chunk → List Chunk → List (List Chunk) → List (List Chunk)
  | [], cur, acc => (cur.reverse :: acc).reverse
  | .x :: rest, cur, acc => listItems rest [] (cur.reverse :: acc)
  | c :: rest, cur, acc => listItems rest (c :: cur) acc

/-- The formula of an item: `$φ$`, or a display, with its label `[(i)]` and its
final `;`, `.`, `,` or `, and` removed. -/
def itemFormula (it : List Chunk) : Option MT :=
  -- (the label of the item, `\item $φ$.\label{one}`, is no part of its statement)
  let it := it.filter fun c => match c with | .r .label _ => false | _ => true
  let it := match it with
    | .p 91 :: rest => (rest.dropWhile (fun (c : Chunk) => match c with
        | .p 93 => false | .w _ | .p _ => true | _ => false)).drop 1
    | _ => it
  let it := match it.reverse with
    | .w a :: .p 44 :: r => if a == w!"and" then r.reverse else it
    | .w a :: r => if a == w!"and" then r.reverse else it
    | _ => it
  let it := match it.reverse with
    | .p c :: r => if c == 59 || c == 46 || c == 44 then r.reverse else it
    | _ => it
  match it with
  | [.m ts] => readFormula ts
  | [.d ts _] => readDisplay ts
  | _ => none

/-- The words that announce a list of equivalent statements: `the following [three] [statements]
are [all] equivalent`. -/
def tfaeWords (cs : List Chunk) : Option (List Chunk) := do
  let opt (ws : List Codes) (r : List Chunk) : List Chunk := match r with
    | .w w :: r' => if ws.contains w then r' else r
    | _ => r
  let r ← kw [w!"the", w!"following"] cs
  let r := opt [w!"two", w!"three", w!"four", w!"five", w!"six", w!"seven", w!"eight"] r
  let r ← kw [w!"are"] (opt [w!"statements", w!"conditions", w!"assertions", w!"properties", w!"claims"] r)
  kw [w!"equivalent"] (opt [w!"all", w!"pairwise", w!"mutually"] r)

/-- The statement of an item (`[(ii)] $f$ is continuous and bounded;`): its label and its
final `;`, `.`, `,` or `, and` removed, read as one or several clauses joined by `and`. -/
def itemClause (it : List Chunk) : Option Clause := do
  let it := it.filter fun c => match c with | .r .label _ => false | _ => true
  let it := match it with
    | .p 91 :: rest => (rest.dropWhile (fun (c : Chunk) => match c with
        | .p 93 => false | .w _ | .p _ => true | _ => false)).drop 1
    | _ => it
  let it := match it.reverse with
    | .w a :: .p 44 :: r => if a == w!"and" then r.reverse else it
    | .w a :: r => if a == w!"and" then r.reverse else it
    | _ => it
  let it := match it.reverse with
    | .p c :: r => if c == 59 || c == 46 || c == 44 then r.reverse else it
    | _ => it
  if it.isEmpty then none
  -- (`There exists $x\in A$ with $φ$ and $ψ$.`: an object with its conditions, before the
  -- clauses joined by `and`)
  let full (x : Option (Clause × List Chunk)) := x.filter fun (_, r) => isEnd r
  let (c, r) ← full (thereIs (it ++ [.p 46])) <|> full (andClauses (it ++ [.p 46])) <|> full (quantHyp (it ++ [.p 46]))
  if isEnd r then some c else none

/-- `the following [statements] are equivalent:` and a list of formulas, or of statements:
each is equivalent to the next (and so all are). -/
def tfae (cs : List Chunk) : Option (List CClause) := do
  -- `[then] exactly one of the following [two] statements holds:` and two statements
  let exactlyOne : Option (List CClause) := do
    let cs := (kw [w!"then"] cs).getD cs
    let r ← kw [w!"exactly", w!"one", w!"of", w!"the", w!"following"] cs
    let r := (kw [w!"two"] r).getD r
    let r ← [w!"statements", w!"assertions", w!"conditions", w!"alternatives", w!"cases", w!"possibilities"].findSome?
      fun n => kw [n] r
    let r ← (kw [w!"holds"] r <|> kw [w!"is", w!"true"] r <|> kw [w!"occurs"] r) >>= punct 58
    let items := (listItems r [] []).filter fun it => match it with
      | [] | [.p 46] => false
      | _ => true
    match ← items.mapM itemClause with
    | [p, q] => some [({ cites := [], clause := .xorC p q } : CClause)]
    | _ => none
  if let some r := exactlyOne then return r
  let r ← tfaeWords cs >>= punct 58
  let items := (listItems r [] []).filter fun it => match it with
    | [] | [.p 46] => false
    | _ => true
  match items.mapM itemFormula with
  | some fs =>
    if fs.length < 2 then none
    else some ((fs.zip (fs.drop 1)).map fun (p, q) => ({ cites := [], clause := .iff p q } : CClause))
  | none =>
    let cls ← items.mapM itemClause
    if cls.length < 2 then none
    else some ((cls.zip (cls.drop 1)).map fun (p, q) => ({ cites := [], clause := .iffC p q } : CClause))

/-- `We write $T$ for $F$.`, `We write $T$ if|when $F$.`, `We write $T$ for [the] NAME.` -/
def notationSent (cs : List Chunk) : Option Sent := do
  let r ← kw [w!"we", w!"write"] cs <|> kw [w!"let", w!"us", w!"write"] cs
  let (_, r1) ← mathChunk r
  match kw [w!"for"] r1, (kw [w!"if"] r1 <|> kw [w!"when"] r1) with
  | some r2, _ =>
    match r2 with
    | [.m _, .p 46] => some (.notation 0 [])
    | _ =>
      let name := (kw [w!"the"] r2 <|> kw [w!"a"] r2 <|> kw [w!"an"] r2).getD r2
      if name.isEmpty || !isEnd (name.drop (name.length - 1)) then none
      else some (.notation 2 name.dropLast)
  | none, some r2 =>
    -- (`if $φ$`, `if $φ$ and $ψ$`: the condition, or all of several joined by `and`)
    let rec conds : Nat → List Chunk → Bool
      | 0, _ => false
      | _ + 1, [.m _, .p 46] => true
      | f + 1, .m _ :: .w a :: rest => a == w!"and" && conds f rest
      | _, _ => false
    if conds 6 r2 then some (.notation 1 []) else none
  | none, none => none

/-- `By a|an WORDS we mean …`, `Throughout[ the|this paper|article], WORDS means …`,
`In this paper|article, WORDS means …`. -/
def meaningSent (cs : List Chunk) : Option Sent := do
  let det (r : List Chunk) : Bool × List Chunk := match kw [w!"a"] r <|> kw [w!"an"] r with
    | some r' => (true, r')
    | none => (false, r)
  let (lhsNoun, ws, body) ← (do
      let r ← kw [w!"by"] cs
      let (n, r) := det r
      let (ws, r1) ← wordsUntil [w!"we"] 8 r []
      let r2 ← kw [w!"we", w!"mean"] r1
      some (n, ws, r2)) <|> (do
      let r ← (kw [w!"throughout"] cs) <|> (kw [w!"in", w!"this", w!"paper"] cs) <|> (kw [w!"in", w!"this", w!"article"] cs)
      let r := (kw [w!"the", w!"paper"] r <|> kw [w!"this", w!"paper"] r <|> kw [w!"this", w!"article"] r <|>
        kw [w!"the", w!"article"] r).getD r
      let r ← punct 44 r
      let (n, r) := det r
      let (ws, r1) ← wordsUntil [w!"means"] 8 r []
      let r2 ← kw [w!"means"] r1
      some (n, ws, r2))
  if ws.isEmpty || !isEnd (body.drop (body.length - 1)) then none else
  let rhs := body.dropLast
  let (rhsNoun, rhs) := det rhs
  if rhs.isEmpty || lhsNoun != rhsNoun then none else
  some (.meaning (ws.map lower) rhs lhsNoun)

/-- A list of formulas and word phrases (`$j,I$ and the fixed profile data`), separated by
`,` and `and`, up to `;`, the end of the sentence, or `[,] and are|is|they …`. -/
def depList (cs : List Chunk) : List (List MTok) × List (List Codes) × List Chunk :=
  let rec go : Nat → List Chunk → List Codes → List (List MTok) → List (List Codes) →
      List (List MTok) × List (List Codes) × List Chunk
    | 0, cs, cur, ms, ws => (ms.reverse, (if cur.isEmpty then ws else cur.reverse :: ws).reverse, cs)
    | f + 1, cs, cur, ms, ws =>
      let flush := if cur.isEmpty then ws else cur.reverse :: ws
      let stop := isEnd cs || (match cs with
        | .p 59 :: _ => true
        | .p 44 :: .w a :: .w b :: _ => a == w!"and" && (b == w!"are" || b == w!"is" || b == w!"they" || b == w!"may")
        | .p 44 :: .w a :: _ => a == w!"they"
        | .w a :: .w b :: _ => a == w!"and" && (b == w!"are" || b == w!"is" || b == w!"they" || b == w!"may")
        | _ => false)
      if stop then (ms.reverse, flush.reverse, cs) else
      match cs with
      | .m ts :: r => go f r [] (ts :: ms) flush
      | .p 44 :: r => go f r [] ms flush
      | .w a :: r => if a == w!"and" then go f r [] ms flush else go f r (a :: cur) ms ws
      | _ => (ms.reverse, flush.reverse, cs)
  go (cs.length + 1) cs [] [] []

/-- The parts of a formula between its commas outside brackets and braces (`u,P_{a,b}`). -/
def topCommas : Nat → Int → List MTok → List MTok → List (List MTok) → List (List MTok)
  | 0, _, cur, _, acc => (cur.reverse :: acc).reverse
  | _ + 1, _, cur, [], acc => (cur.reverse :: acc).reverse
  | f + 1, d, cur, t :: ts, acc =>
    if d == 0 && t == .sym 44 then topCommas f d [] ts (cur.reverse :: acc) else
    let d' := match t with
      | .lb | .setl | .sym 40 | .sym 91 | .begin _ => d + 1
      | .rb | .setr | .sym 41 | .sym 93 | .finish _ => d - 1
      | _ => d
    topCommas f d' (t :: cur) ts acc

/-- The symbols of a formula of constants with their sign: `C`, `C_{j,I}>0`,
`b_{j,I},d_{j,I}\ge0`. -/
def constSyms (ts : List MTok) : Option (List (MT × Nat)) := do
  let (ts, sign) := match ts.reverse with
    | .digit 0 :: .sym 62 :: r => (r.reverse, 1)
    | .digit 0 :: .cmd g :: r =>
      if g == w!"ge" || g == w!"geq" || g == w!"geqslant" then (r.reverse, 2) else (ts, 0)
    | _ => (ts, 0)
  let parts := (topCommas (ts.length + 1) 0 [] ts []).filter (!·.isEmpty)
  if parts.isEmpty then none
  parts.mapM fun p => do
    let m ← readFormula p
    match m with
    | .id _ | .sub (.id _) _ => some (m, sign)
    | _ => none

/-- `Throughout, $C$ and $C_m$ denote positive constants.`, `In the definitions below,
$C_{j,I}>0$ and $b_{j,I},d_{j,I}\ge0$ may depend on $j,I$ and the fixed profile data, and
are uniform in band, label and point.`, `Here and below, $K$ denotes a positive constant
that depends only on $n$.`: generic constants. -/
def genericSent (cs : List Chunk) : Option Sent := do
  -- where the convention holds (a convention sentence starts with it, or with `The constants`)
  let lead := (kw [w!"throughout"] cs <|> kw [w!"in", w!"this", w!"paper"] cs <|> kw [w!"in", w!"this", w!"article"] cs <|>
    kw [w!"here", w!"and", w!"below"] cs <|> kw [w!"here", w!"and", w!"in", w!"what", w!"follows"] cs <|>
    kw [w!"in", w!"what", w!"follows"] cs <|> kw [w!"in", w!"the", w!"following"] cs <|> kw [w!"below"] cs <|>
    (do
      -- `In the definitions|lemmas|estimates below`
      let r ← kw [w!"in", w!"the"] cs
      match r with
      | .w _ :: .w b :: r' => if b == w!"below" then some r' else
        match r' with
        | .w c :: r'' => if c == w!"below" then some r'' else none
        | _ => none
      | _ => none))
  let r := lead.getD cs
  let r := (kw [w!"the", w!"paper"] r <|> kw [w!"this", w!"paper"] r <|> kw [w!"this", w!"article"] r).getD r
  let r := (punct 44 r).getD r
  let (theConstants, r) := match kw [w!"the", w!"constants"] r with
    | some r' => (true, r')
    | none => (false, r)
  if lead.isNone && !theConstants then none
  -- the constants: formulas separated by `,` and `and`
  let rec syms : Nat → List Chunk → List (MT × Nat) → Option (List (MT × Nat) × List Chunk)
    | 0, _, _ => none
    | f + 1, cs, acc => do
      let (ts, r) ← mathChunk cs
      let acc := acc ++ (← constSyms ts)
      match (punct 44 r >>= fun r' => (kw [w!"and"] r').getD r' |> some) <|> kw [w!"and"] r with
      | some r' => match r' with
        | .m _ :: _ => syms f r' acc
        | _ => some (acc, r)
      | none => some (acc, r)
  let (ms, r1) ← syms (r.length + 1) r []
  -- `denote[s] [positive|non-negative] constant[s]`
  let (ms, r2, named) : List (MT × Nat) × List Chunk × Bool := match kw [w!"denote"] r1 <|> kw [w!"denotes"] r1 <|>
      kw [w!"are"] r1 <|> kw [w!"is"] r1 with
    | some r' =>
      let r' := (kw [w!"a"] r').getD r'
      let (sign, r'') := match kw [w!"positive"] r' with
        | some x => (1, x)
        | none => match kw [w!"nonnegative"] r' <|> kw [w!"non", w!"negative"] r' <|> (do let x ← kw [w!"non"] r'; let x ← punct 45 x; kw [w!"negative"] x) with
          | some x => (2, x)
          | none => (0, r')
      match kw [w!"constants"] r'' <|> kw [w!"constant"] r'' <|> kw [w!"generic", w!"constants"] r'' with
      | some x => (ms.map (fun (m, s) => (m, if sign == 0 then s else sign)), x, true)
      | none =>
        -- `The constants $c$ and $c_m$ are positive [and independent of $N$]`
        if theConstants && sign != 0 then (ms.map (fun (m, s) => (m, if s == 0 then sign else s)), r'', true)
        else (ms, r1, false)
    | none => (ms, r1, false)
  -- what the constants may depend on, and what they are uniform in
  let rec clauses : Nat → List Chunk → Option (List (List MTok) × List (List Codes)) →
      (List (List MTok) × List (List Codes)) → Option (Option (List (List MTok) × List (List Codes)) ×
        (List (List MTok) × List (List Codes)))
    | 0, _, _, _ => none
    | f + 1, cs, deps, uni =>
      if isEnd cs then some (deps, uni) else
      let cs := (punct 44 cs <|> punct 59 cs).getD cs
      let cs := (kw [w!"and"] cs).getD cs
      let cs := (kw [w!"they"] cs <|> kw [w!"that"] cs <|> kw [w!"which"] cs <|> kw [w!"each"] cs).getD cs
      -- `may differ by row and` (each occurrence is its own constant)
      let cs := (do
          let x ← kw [w!"may", w!"differ", w!"by"] cs
          match x with
          | .w _ :: .w a :: x' => if a == w!"and" then some (Chunk.w w!"may" :: x') else none
          | _ => none).getD cs
      let depOn := kw [w!"may", w!"depend", w!"only", w!"on"] cs <|> kw [w!"may", w!"depend", w!"on"] cs <|>
        kw [w!"depend", w!"only", w!"on"] cs <|> kw [w!"depends", w!"only", w!"on"] cs <|>
        kw [w!"depend", w!"on"] cs <|> kw [w!"depends", w!"on"] cs <|> kw [w!"depending", w!"only", w!"on"] cs <|>
        kw [w!"depending", w!"on"] cs
      match depOn with
      | some r' =>
        let (ms, ws, rest) := depList r'
        if ms.isEmpty && ws.isEmpty then none else
        let old := deps.getD ([], [])
        clauses f rest (some (old.1 ++ ms, old.2 ++ ws)) uni
      | none =>
        let uniIn := kw [w!"are", w!"uniform", w!"in"] cs <|> kw [w!"is", w!"uniform", w!"in"] cs <|>
          kw [w!"uniform", w!"in"] cs <|> kw [w!"are", w!"independent", w!"of"] cs <|>
          kw [w!"is", w!"independent", w!"of"] cs <|> kw [w!"independent", w!"of"] cs
        match uniIn with
        | some r' =>
          let (ms, ws, rest) := depList r'
          if ms.isEmpty && ws.isEmpty then none else
          clauses f rest deps (uni.1 ++ ms, uni.2 ++ ws)
        | none => none
  let (deps, uni) ← clauses 6 r2 none ([], [])
  -- a convention says that the symbols are constants, or what they depend on
  if !named && deps.isNone && uni.1.isEmpty && uni.2.isEmpty then none
  some (.generic ms deps uni)

/-- `[Throughout,] [all] [the] implied constants [in …] are absolute.`, `… may depend [only] on
$k$ [and $\varepsilon$].`: the convention for the constant of `\ll`, `\gg` and `O(…)`, a
positive generic constant (`@ll`). -/
def impliedSent (cs : List Chunk) : Option Sent := do
  let r := ((kw [w!"throughout"] cs <|> kw [w!"in", w!"this", w!"paper"] cs <|> kw [w!"in", w!"what", w!"follows"] cs).map
    fun r => (punct 44 r).getD r).getD cs
  let r := (kw [w!"all"] r).getD r
  let r := (kw [w!"the"] r).getD r
  let r ← kw [w!"implied", w!"constants"] r <|> kw [w!"implicit", w!"constants"] r <|>
    kw [w!"implied", w!"constant"] r <|> kw [w!"implicit", w!"constant"] r
  -- (`in the $O$- and $\ll$-notation`: which notation)
  let stop (c : Chunk) : Bool := match c with
    | .w w => [w!"are", w!"is", w!"may", w!"depend", w!"depends"].contains w
    | _ => false
  let r := r.dropWhile (!stop ·)
  match kw [w!"are", w!"absolute"] r <|> kw [w!"is", w!"absolute"] r with
  | some r' => if isEnd r' then some (.generic [(.id w!"@ll", 1)] (some ([], [])) ([], [])) else none
  | none => do
    let r' ← kw [w!"may", w!"depend", w!"only", w!"on"] r <|> kw [w!"may", w!"depend", w!"on"] r <|>
      kw [w!"depend", w!"only", w!"on"] r <|> kw [w!"depends", w!"only", w!"on"] r <|>
      kw [w!"depend", w!"on"] r <|> kw [w!"depends", w!"on"] r
    let (ms, ws, rest) := depList r'
    if (ms.isEmpty && ws.isEmpty) || !isEnd rest then none else
    some (.generic [(.id w!"@ll", 1)] (some (ms, ws)) ([], []))

/-- `[We say that] a NP $f$ belongs to|is in|lies in $\mathcal M_\alpha$ if COND`, COND being
`$φ$ [for every B]` or `for every B, $φ$`. -/
def memberDef (cs : List Chunk) : Option Sent := do
  let r := (kw [w!"we", w!"say", w!"that"] cs).getD cs
  let r ← kw [w!"a"] r <|> kw [w!"an"] r
  let (np, r1) ← chunksUntil [w!"belongs", w!"is", w!"lies"] r []
  let r2 ← kw [w!"belongs", w!"to"] r1 <|> kw [w!"is", w!"in"] r1 <|> kw [w!"lies", w!"in"] r1
  let (cls, r3) ← formula r2
  match cls with
  | .id _ | .sub (.id _) (.id _) => pure ()
  | _ => none
  let r4 ← kw [w!"if"] r3
  let forEvery (cs : List Chunk) : Option (List Chunk) :=
    kw [w!"for", w!"every"] cs <|> kw [w!"for", w!"all"] cs <|> kw [w!"for", w!"each"] cs
  (do
    let r5 ← forEvery r4
    let (b, r6) ← everyBinders r5
    let r7 ← punct 44 r6
    let (φ, r8) ← (display r7).map (fun (m, _, r) => (m, r)) <|> formula r7
    if isEnd r8 then some (.defMember np cls φ [b]) else none) <|>
  (do
    let (φ, r5) ← (display r4).map (fun (m, _, r) => (m, r)) <|> formula r4
    if isEnd r5 then some (.defMember np cls φ []) else do
    let r6 ← forEvery (optPunct 44 r5)
    let (b, r7) ← everyBinders r6
    if isEnd r7 then some (.defMember np cls φ [b]) else none)

/-- `Throughout, $p$ and $q$ denote integers.`, `In this paper, the letters $s,t$ always
denote integers.`, `Here and below, $d$ is an integer.`: a convention about letters. -/
def lettersSent (cs : List Chunk) : Option Sent := do
  let r ← kw [w!"throughout"] cs <|> kw [w!"in", w!"this", w!"paper"] cs <|> kw [w!"in", w!"this", w!"article"] cs <|>
    kw [w!"here", w!"and", w!"below"] cs <|> kw [w!"in", w!"what", w!"follows"] cs <|>
    kw [w!"in", w!"the", w!"following"] cs <|> kw [w!"below"] cs
  let r := (kw [w!"the", w!"paper"] r <|> kw [w!"this", w!"paper"] r <|> kw [w!"this", w!"article"] r).getD r
  let r := optPunct 44 r
  let r := (kw [w!"the", w!"letters"] r <|> kw [w!"the", w!"letter"] r).getD r
  -- the letters: formulas `$p$`, `$s,t$`, separated by `,` and `and`
  let rec vars : Nat → List Chunk → List Codes → Option (List Codes × List Chunk)
    | 0, _, _ => none
    | f + 1, cs, acc => do
      let (ts, r) ← mathChunk cs
      let names ← ((ts.splitBy fun a b => a != .sym 44 && b != .sym 44).filter (· != [.sym 44])).mapM fun p =>
        match p with
        | [.id v] => some v
        | _ => none
      let acc := acc ++ names
      match (punct 44 r >>= fun r' => some ((kw [w!"and"] r').getD r')) <|> kw [w!"and"] r with
      | some r' => match r' with
        | .m _ :: _ => vars f r' acc
        | _ => some (acc, r)
      | none => some (acc, r)
  let (vs, r1) ← vars (r.length + 1) r []
  let r1 := (kw [w!"always"] r1).getD r1
  let r2 ← anyKw [[w!"denote", w!"integers"], [w!"denotes", w!"an", w!"integer"], [w!"are", w!"integers"],
    [w!"is", w!"an", w!"integer"], [w!"stand", w!"for", w!"integers"], [w!"stands", w!"for", w!"an", w!"integer"]] r1
  if vs.isEmpty || !isEnd r2 then none else some (.letters vs)

/-! ### Hypotheses of a proof: assumptions, cases and contradictions -/

/-- `CLAUSE [and CLAUSE]`, `CLAUSE, and that CLAUSE`: the hypotheses of an assumption or
of the heading of a case. -/
def hypClauses : Nat → List Chunk → List Clause → List (List Chunk) → Option (List Clause × List Chunk)
  | 0, _, _, _ => none
  | f + 1, cs, acc, spans => do
    -- (a clause that stops inside the hypothesis is no reading of it: then the hypothesis
    -- with its binders first, or an existence)
    let goesOn (r : List Chunk) : Bool := clauseEnd r || (match r with | .w w :: _ => w == w!"and" || w == w!"for" | _ => false)
    -- (each reading is made once: the kernel audit evaluates this without sharing)
    let (h0, r0) ← match clause cs <|> everyIsClause cs with
      | some x => if goesOn x.2 then some x else (quantHyp cs <|> thereIs cs <|> some x)
      | none => quantHyp cs <|> thereIs cs
    -- (`Suppose that $f(n)=0$ for all integers $n$.`: the binders after the clause, as after a
    -- claim)
    let (h, r) := everyNPAfter h0 r0
    -- (`Suppose that $f(b)\ge0$ and $f(b)\le1$ for every real number $b$.`: the phrase binds the
    -- last clauses before it that name its object, as after a claim, not the last one alone,
    -- which would leave the `b` of the first a variable of its own)
    let phrase := r0.take (r0.length - r.length)
    let vs : List Codes := match phrase.find? (fun c => match c with | .m _ => true | _ => false) with
      | some (.m ts) => (ts.takeWhile fun t => match t with | .id _ | .sym 44 => true | _ => false).filterMap
          fun t => match t with | .id v => some v | _ => none
      | _ => []
    -- (not a clause with a range of its own, `$x>0$ for some $x\in A$, and that $x<1$ for all $x\in A$`)
    let namesOf (ws : List Codes) (sp : List Chunk) : Bool := !rangesOver ws sp && sp.any fun c => match c with
      | .m ts | .d ts _ => ws.any fun v => ts.contains (.id v)
      | _ => false
    let run := (spans.takeWhile (namesOf vs)).length
    -- (`… and $g(t)\le1$ for every $t\in[0,1]$`: the clause has taken the binder, a formula)
    let scopedB := if !phrase.isEmpty then none else lastScope 8 h
    let runS := match scopedB with
      | some (bvs, _, _) => (spans.takeWhile (namesOf bvs)).length
      | none => 0
    let (h, acc, spans) :=
      if !phrase.isEmpty && !vs.isEmpty && run > 0 then
        ((everyNPAfter (Clause.both ((acc.take run).reverse ++ [h0])) r0).1, acc.drop run, spans.drop run)
      else match scopedB with
        | some (bvs, d, h1) =>
          if runS == 0 then (h, acc, spans) else
          (Clause.under (.every bvs d) (Clause.both ((acc.take runS).reverse ++ [h1])), acc.drop runS, spans.drop runS)
        | none => (h, acc, spans)
    let more (r : List Chunk) : Option (List Chunk) := kw [w!"and", w!"that"] r <|> kw [w!"and"] r
    match more r <|> (punct 44 r >>= more) with
    | some r' => hypClauses f r' (h :: acc) (cs.take (cs.length - r.length) :: spans)
    | none => some ((h :: acc).reverse, r)

/-- Whether a formula of the chunks names one of the letters. -/
def namesOne (letters : List Codes) (cs : List Chunk) : Bool := cs.any fun c => letters.any (chunkNames · c)

/-- Whether each range in a condition of several statements belongs to the statement before it alone, `$n=k^2$ for some integer $k$ and $n>5$`: at its end the
condition ends, or `and` stands before a statement that is no second object of the range (`Math.hasAlso`, a verb, a left side that is no letter) and that does
not name its letters. `wide`: words that may reach over several statements. `own`: the letters of the description, where each statement has to name one. -/
def rangesApart (wide : List Codes) (own : Option (List Codes)) : Nat → List Chunk → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, .w w :: rest =>
    let ofOwn (cs : List Chunk) : Bool := own.all fun vs => namesOne vs (cs.takeWhile fun c => match c with | .w w => w != w!"and" | _ => true)
    if w == w!"and" then ofOwn rest && rangesApart wide own f rest else
    if w != w!"for" then !wide.contains w && rangesApart wide own f rest else
    match rest with
    | .w q :: r =>
      let words := r.takeWhile fun c => match c with | .w w => !wide.contains w && w != w!"and" | _ => false
      match r.drop words.length with
      | .m ts :: r =>
        let bound := ((nounMath ts).map (·.1)).orElse fun _ => lettersAlone ts
        -- (`for some integers $a$ and $b$`)
        let second : Option (List Codes × List Chunk) := match r with
          | .w a :: .m us :: r' => if a != w!"and" || Math.hasAlso us || (match r' with | [] => false | .w b :: _ => b != w!"and" | _ => true) then none else
            (lettersAlone us).map (·, r')
          | _ => none
        let letters := bound.getD [] ++ (second.map (·.1)).getD []
        [w!"some", w!"every", w!"each", w!"all"].contains q && bound.isSome && match (second.map (·.2)).getD r with
          | [] => true
          | .w a :: r' => a == w!"and" && !namesOne letters r' && ofOwn r' && rangesApart wide own f r' && (match r' with
            | .m us :: .w v :: _ => Math.hasAlso us || statementVerbs.contains v || (nounMath us).isNone && (lettersAlone us).isNone
            | .m us :: _ => Math.hasAlso us || (nounMath us).isNone && (lettersAlone us).isNone
            | _ => false)
          | _ => false
      | _ => false
    | _ => false
  | _ + 1, .p _ :: _ => false
  | f + 1, _ :: rest => rangesApart wide own f rest

/-- The condition of a description: a statement, an existence, a statement with its range behind it (`such that $k^2>50$ for every integer $k>m$`), or
several statements joined by `and`. Not several with a word that may reach over more than one of them, and with a range each of them is about the letters
`own` of the description. -/
def descCondition (own : List Codes) (cs : List Chunk) : Option (Clause × List Chunk) := do
  let (hs, r) ← hypClauses 8 cs [] []
  match hs with
  | [c] => some (c, r)
  | _ =>
    let wide : List Codes := [w!"or", w!"if", w!"iff", w!"either", w!"neither", w!"nor", w!"unless", w!"when", w!"whenever", w!"provided", w!"every", w!"each",
      w!"all", w!"any", w!"some", w!"no", w!"there", w!"for", w!"not", w!"with", w!"such", w!"where"]
    let words := cs.take (cs.length - r.length)
    let ranged : Bool := words.any fun c => match c with | .w w => w == w!"for" | _ => false
    if rangesApart wide (if ranged then some own else none) (cs.length + 2) (if ranged then .w w!"and" :: words else words) then some (Clause.both hs, r) else none

/-- `the least|smallest|minimal NP [such that|for which CLAUSE]`, `the largest|greatest|maximal
…`, `the unique|only NP …`, `the number of NPs [such that|for which CLAUSE]` (the clause may be a
display): the kind, the noun phrase, the clause and the chunks after it. `s`: what is defined, whose letter the condition names where the noun phrase has
none of its own. -/
def description (s : MT) (cs : List Chunk) : Option (DescKind × List Chunk × Option Clause × List Chunk) := do
  let r ← kw [w!"the"] cs
  let (k, r) ← match r with
    | .w w :: r' =>
      if [w!"least", w!"smallest", w!"minimal"].contains w then some (DescKind.least, r')
      else if [w!"largest", w!"greatest", w!"maximal"].contains w then some (.greatest, r')
      else if [w!"unique", w!"only"].contains w then some (.unique, r')
      else if w == w!"number" then (kw [w!"of"] r').map (.count, ·)
      else none
    | _ => none
  -- the noun phrase ends at `such that`, `for which`, a comma or the end of the sentence
  let stops (cs : List Chunk) : Bool :=
    (kw [w!"such", w!"that"] cs).isSome || (kw [w!"for", w!"which"] cs).isSome || isEnd cs ||
      (punct 44 cs).isSome
  let rec upTo : Nat → List Chunk → List Chunk → Option (List Chunk × List Chunk)
    | 0, _, _ => none
    | f + 1, cs, acc =>
      if stops cs then some (acc.reverse, cs) else
      match cs with
      | [] => none
      | c :: rest => upTo f rest (c :: acc)
  let (np, r1) ← upTo (r.length + 1) r []
  if np.isEmpty then none else
  let letter (ts : List MTok) : Option Codes := ts.findSome? fun t => match t with
    | .id v => some v
    | .cmd g => if isLetterName g then some (Math.cmdKey g) else none
    | _ => none
  let rec head : Nat → MT → Option Codes
    | 0, _ => none
    | f + 1, m => match m with | .id v => some v | .sub b _ | .app b _ => head f b | _ => none
  let own : Option Codes := (((.w [] :: np).zip np).findSome? fun (a, b) => match a, b with
    | .w w, .m ts => if [w!"of", w!"in", w!"on", w!"over", w!"from", w!"to", w!"than", w!"with", w!"by", w!"between", w!"and"].contains w then none else letter ts
    | _, _ => none).orElse fun _ => head 8 s
  match kw [w!"such", w!"that"] r1 <|> kw [w!"for", w!"which"] r1 with
  | some r2 =>
    match display r2 with
    | some (m, _, r3) => some (k, np, some (.holds m), r3)
    | none =>
      match (clause r2).filter (isEnd ·.2) <|> (descCondition own.toList r2).filter (isEnd ·.2) <|> clause r2 with
      | some (c, r3) => some (k, np, some c, r3)
      | none => none
  | none => some (k, np, none, r1)

/-- A definition by a description (`Sent.defDesc`), under the binder `b` of a `For B,` before it. -/
def descSent (b : Option Bind) (cs : List Chunk) : Option Sent :=
  let cs := (kw [w!"we"] cs).getD cs
  let finish (s : MT) (r : List Chunk) : Option Sent := do
    let (k, np, c, r') ← description s r
    if isEnd r' then some (.defDesc b s k np c none) else none
  (do
    let r ← kw [w!"let"] cs <|> kw [w!"define"] cs
    let (s, r1) ← formula r
    let r2 ← kw [w!"be"] r1 <|> kw [w!"denote"] r1 <|> kw [w!"to", w!"be"] r1 <|> kw [w!"as"] r1
    finish s r2) <|>
  (do
    let r ← kw [w!"write"] cs
    let (s, r1) ← formula r
    let r2 ← kw [w!"for"] r1
    finish s r2) <|>
  (do
    let r ← kw [w!"denote", w!"by"] cs
    let (s, r1) ← formula r
    finish s r1)

/-- Words that add a hypothesis to those made before. -/
def wAdditive : List (List Codes) :=
  [[w!"further"], [w!"furthermore"], [w!"moreover"], [w!"also"], [w!"additionally"],
   [w!"in", w!"addition"]]
/-- Words that begin another case: the hypothesis takes the place of the one before it. -/
def wCaseLike : List (List Codes) :=
  [[w!"now"], [w!"next"], [w!"instead"], [w!"second"], [w!"secondly"], [w!"third"], [w!"thirdly"],
   [w!"conversely"], [w!"otherwise"], [w!"finally"], [w!"lastly"], [w!"on", w!"the", w!"other", w!"hand"]]
/-- Words that announce a first case: the hypothesis is an assumption like any other
(the case after it takes its place). -/
def wFirst : List (List Codes) := [[w!"first"], [w!"firstly"]]
/-- Words that say a hypothesis is made to be refuted. -/
def wForContradiction : List (List Codes) :=
  [[w!"for", w!"the", w!"sake", w!"of", w!"a", w!"contradiction"],
   [w!"for", w!"the", w!"sake", w!"of", w!"contradiction"], [w!"for", w!"a", w!"contradiction"],
   [w!"for", w!"contradiction"], [w!"by", w!"way", w!"of", w!"contradiction"],
   [w!"by", w!"contradiction"], [w!"to", w!"the", w!"contrary"], [w!"on", w!"the", w!"contrary"],
   [w!"towards", w!"a", w!"contradiction"], [w!"toward", w!"a", w!"contradiction"], [w!"to", w!"obtain", w!"a", w!"contradiction"],
   [w!"to", w!"get", w!"a", w!"contradiction"], [w!"to", w!"derive", w!"a", w!"contradiction"], [w!"to", w!"reach", w!"a", w!"contradiction"],
   [w!"aiming", w!"for", w!"a", w!"contradiction"], [w!"seeking", w!"a", w!"contradiction"], [w!"arguing", w!"by", w!"contradiction"]]

/-- The words around `assume`: whether they add a hypothesis, begin a case, or make the
hypothesis for contradiction; and the rest. -/
def supposeMods : Nat → List Chunk → Bool × Bool × Bool → (Bool × Bool × Bool) × List Chunk
  | 0, cs, fl => (fl, cs)
  | f + 1, cs, (a, k, x) =>
    let cs' := optPunct 44 cs
    match anyKw wForContradiction cs' with
    | some r => supposeMods f r (a, k, true)
    | none =>
      match anyKw wAdditive cs' with
      | some r => supposeMods f r (true, k, x)
      | none =>
        match anyKw wCaseLike cs' with
        | some r => supposeMods f r (a, true, x)
        | none =>
          match anyKw wFirst cs' with
          | some r => supposeMods f r (a, k, x)
          | none => ((a, k, x), cs)

/-- `Assume [that] CLAUSE [and CLAUSE].`, `Suppose …`, `We assume …`, `Let us assume …`,
`Without loss of generality, assume …`, `We may assume …`, with the words of
`supposeMods` before or after the verb. -/
def supposeSent (cs : List Chunk) : Option Sent := do
  let (fl, r) := supposeMods 3 cs (false, false, false)
  let r := optPunct 44 r
  -- (`Without loss of generality, assume …`, `We may assume …`: a hypothesis like any
  -- other. That it costs nothing is not a sentence of the proof: the result has to
  -- follow in Lean from the steps made under it)
  let wlog (r : List Chunk) : List Chunk :=
    optPunct 44 ((anyKw [[w!"without", w!"loss", w!"of", w!"generality"], [w!"without", w!"restriction"],
      [w!"wlog"]] r).getD r)
  let r := wlog r
  let r := (anyKw [[w!"let", w!"us"], [w!"we", w!"may", w!"and", w!"do"], [w!"we", w!"may", w!"therefore"],
    [w!"we", w!"may", w!"thus"], [w!"we", w!"may"], [w!"we", w!"can"], [w!"one", w!"may"], [w!"we"]] r).getD r
  let r := wlog r
  -- (`We now assume that`, `We further suppose that`)
  let (fl, r) := supposeMods 3 r fl
  let r ← kw [w!"assume"] r <|> kw [w!"suppose"] r
  let ((additive, caseLike, contra), r) := supposeMods 3 r fl
  let r := wlog (optPunct 44 r)
  let r := (kw [w!"that"] r).getD r
  let asBinder : Option Bind := match r with
    | [.m ts, .p 46] => (binderMath ts).map fun (vs, d) => Bind.every vs d
    | _ => none
  -- `Suppose that $a$ and $b$ are positive integers.`: of new variables, as `Let`
  let plural : Option Bind := do
    let (ts, r1) ← joinedVars r
    let r2 ← kw [w!"are"] r1
    let (b, r3) ← pluralNoun ts r2
    if isEnd r3 then some b else none
  -- `Suppose that $n$ is a positive integer.`
  let singular : Option Bind := do
    let (ts, r1) ← mathChunk r
    let v ← match ts with | [.id _] => some ts | _ => if subName ts then some ts else none
    let r2 ← kw [w!"is", w!"a"] r1 <|> kw [w!"is", w!"an"] r1
    let ws := r2.takeWhile (fun c => match c with | .w _ | .p 45 => true | _ => false)
    if ws.isEmpty || !isEnd (r2.drop ws.length) then none else some (.noun (ws ++ [.m v]))
  -- `Suppose $f\colon\mathbb{R}\to\mathbb{R}$ is differentiable [and $f'$ is bounded]`: the
  -- map with the adjectives, then the other hypotheses (the binder in `many`, see `supposeIn`)
  let sigForm : Option (Bind × List Chunk) := do
    let (ts, r1) ← mathChunk r
    let _ ← readSig ts
    let r2 ← kw [w!"is"] r1
    let ws := r2.takeWhile (fun (c : Chunk) => match c with
      | .w w => w != w!"and" && w != w!"such" && w != w!"with" | .p 45 => true | _ => false)
    if ws.isEmpty || (kw [w!"a"] r2).isSome || (kw [w!"an"] r2).isSome then none
    some (Bind.noun (ws ++ [.w w!"map", .m ts]), r2.drop ws.length)
  if let some (b, rest) := sigForm then
    if isEnd rest then return .suppose [] additive caseLike contra (some (.many [b]))
    let r' ← kw [w!"and"] rest
    let (hs, r1) ← hypClauses 4 r' [] []
    if isEnd r1 then return .suppose hs additive caseLike contra (some (.many [b])) else none
  let asBinder := asBinder <|> (plural <|> singular).map Bind.hyp
  -- `Suppose that $f\colon\mathbb{R}\to\mathbb{R}$ is a continuous function with $f(0)=1$.`:
  -- as `Let $f\colon\mathbb{R}\to\mathbb{R}$ be a continuous function with $f(0)=1$.`, where
  -- nothing else reads it (of a variable that is bound already it is not read: `supposeIn`).
  -- A map with its signature is a new variable, as in `sigForm`: its binder comes first.
  let sigFirst : Bool := match r with
    | .m ts :: _ => (readSig ts).isSome
    | _ => false
  let asLet (_ : Unit) : Option Sent := do
    let .m ts :: .w i :: .w a :: r1 := r | none
    if i != w!"is" || !(a == w!"a" || a == w!"an") then none
    let (b, r2) ← letBinder (.m ts :: .w w!"be" :: .w a :: r1)
    if !isEnd r2 then none
    if sigFirst then return .suppose [] additive caseLike contra (some (.many [b]))
    match b with
    | .many [_] => none
    | _ => some (.suppose [] additive caseLike contra (some b))
  if sigFirst then if let some s := asLet () then return s
  match hypClauses 4 r [] [] with
  | some (hs, r1) => if isEnd r1 then some (.suppose hs additive caseLike contra asBinder) else asLet ()
  | none => asLet ()

/-- The words of a contradiction. -/
def wContradiction : List (List Codes) :=
  [[w!"this", w!"is", w!"a", w!"contradiction"], [w!"this", w!"is", w!"absurd"],
   [w!"this", w!"is", w!"impossible"], [w!"this", w!"is", w!"not", w!"possible"], [w!"this", w!"is", w!"contradictory"],
   [w!"this", w!"cannot", w!"happen"], [w!"this", w!"cannot", w!"occur"], [w!"this", w!"cannot", w!"hold"], [w!"this", w!"cannot", w!"be"],
   [w!"this", w!"leads", w!"to", w!"a", w!"contradiction"], [w!"this", w!"results", w!"in", w!"a", w!"contradiction"],
   [w!"we", w!"derive", w!"a", w!"contradiction"], [w!"we", w!"find", w!"a", w!"contradiction"], [w!"this", w!"gives", w!"a", w!"contradiction"],
   [w!"this", w!"yields", w!"a", w!"contradiction"], [w!"this", w!"contradicts"],
   [w!"we", w!"get", w!"a", w!"contradiction"], [w!"we", w!"reach", w!"a", w!"contradiction"],
   [w!"we", w!"have", w!"a", w!"contradiction"], [w!"we", w!"arrive", w!"at", w!"a", w!"contradiction"],
   [w!"we", w!"obtain", w!"a", w!"contradiction"], [w!"a", w!"contradiction"], [w!"contradiction"]]

/-- `[Hence] this is a contradiction.`, `We obtain a contradiction.`, `This contradicts
Lemma~\ref{l}.`, `This is a contradiction to \eqref{l}.`, `This contradicts our
assumption.` -/
def contradictionSent (cs : List Chunk) : Option Sent := do
  let (_, cs) := marker cs
  let cs := match kw [w!"but"] cs with
    | some r => optPunct 44 r
    | none => cs
  let r ← anyKw wContradiction cs
  let r := (kw [w!"with"] r <|> kw [w!"to"] r).getD r
  match cite r with
  | some (l, r') => if isEnd r' then some (.contradiction [l]) else none
  | none =>
    let r := (anyKw [[w!"our", w!"assumption"], [w!"the", w!"assumption"], [w!"our", w!"hypothesis"],
      [w!"the", w!"hypothesis"]] r).getD r
    if isEnd r then some (.contradiction []) else none

/-- The words at the end of a sentence, behind a comma, that say that it is a contradiction: `a contradiction`, `which is absurd`, `contradicting our assumption`. -/
def contradictionEnds : List (List Codes) :=
  let ofAssumption : List (List Codes) := [[w!"contradicting"], [w!"which", w!"contradicts"], [w!"a", w!"contradiction", w!"to"]].flatMap fun p =>
    [[w!"our", w!"assumption"], [w!"the", w!"assumption"], [w!"our", w!"hypothesis"], [w!"the", w!"hypothesis"]].map (p ++ ·)
  [[w!"a", w!"contradiction"], [w!"which", w!"is", w!"a", w!"contradiction"],
    [w!"which", w!"is", w!"absurd"], [w!"which", w!"is", w!"impossible"], [w!"which", w!"is", w!"not", w!"possible"],
    [w!"which", w!"cannot", w!"happen"], [w!"which", w!"cannot", w!"occur"], [w!"which", w!"cannot", w!"be"]] ++ ofAssumption

/-- The sentence without a final `, a contradiction.` (`, which is a contradiction.`, `,
which is absurd.`, `, which is impossible.`, `, which cannot happen.`, `, contradicting our assumption.`), if it ends so. -/
def stripContradiction (cs : List Chunk) : Option (List Chunk) :=
  let strip (ws : List Codes) : Option (List Chunk) :=
    let n := ws.length + 2
    if cs.length ≤ n then none else
    match cs.drop (cs.length - n) with
    | .p 44 :: r =>
      match kw ws r with
      | some [.p 46] => some (cs.take (cs.length - n) ++ [.p 46])
      | _ => none
    | _ => none
  contradictionEnds.findSome? strip

/-- The heading of a case, after `\item`: `\emph{$x\ge0$.}`, `\emph{Case 1: $x\ge0$ and
$y<0$.}`, `\emph{Case (b): $n$ is even.}` -/
def caseHeading (cs : List Chunk) : Option Sent := do
  -- the cases of an induction: `Base case: $n=1$.` and `Induction step: $n\ge2$.` are
  -- cases, `Induction step.` a heading without a hypothesis (the hypothesis of the
  -- induction is a sentence)
  if let some r := anyKw [[w!"induction", w!"step"], [w!"inductive", w!"step"]] cs then
    if isEnd r then return .caseOf []
  let cs := match anyKw [[w!"base", w!"case"], [w!"induction", w!"base"], [w!"base"],
      [w!"induction", w!"step"], [w!"inductive", w!"step"]] cs with
    | some (.p 58 :: r) => r
    | some r => r
    | none => cs
  let r := match kw [w!"case"] cs with
    | some r =>
      match r with
      | .p 40 :: .w _ :: .p 41 :: .p 58 :: r' => r'
      | .w _ :: .p 58 :: r' => r'
      | .p 58 :: r' => r'
      | r' => r'
    | none => cs
  let (hs, r1) ← hypClauses 4 r [] []
  if isEnd r1 then some (.caseOf hs) else none

/-- `We distinguish|consider [the following] two cases[.:]`, `There are three cases.`, `We
argue by cases.`, `We argue|proceed by contradiction.`, `The proof is by contradiction.`,
`We argue|proceed by induction on $n$.` -/
def organizeSent (cs : List Chunk) : Option Sent :=
  let (_, cs) := marker cs
  let done (r : List Chunk) : Bool := match r with
    | [.p 46] | [.p 58] => true
    | _ => false
  let caseWords : List Codes := [w!"two", w!"three", w!"four", w!"five", w!"six", w!"several",
    w!"the", w!"following", w!"different", w!"separate", w!"cases"]
  let cases : Option Sent := do
    let r ← anyKw [[w!"we", w!"distinguish"], [w!"we", w!"consider"], [w!"there", w!"are"],
      [w!"we", w!"argue", w!"by"], [w!"we", w!"distinguish", w!"between"]] cs
    let ws := r.takeWhile fun c => match c with
      | .w v => caseWords.contains v
      | _ => false
    let named := ws.any fun c => match c with
      | .w v => v == w!"cases"
      | _ => false
    if named && done (r.drop ws.length) then some .organizes else none
  let contra : Option Sent := do
    let r ← anyKw [[w!"we", w!"argue", w!"by", w!"contradiction"], [w!"we", w!"proceed", w!"by", w!"contradiction"],
      [w!"the", w!"proof", w!"is", w!"by", w!"contradiction"],
      [w!"we", w!"argue", w!"by", w!"way", w!"of", w!"contradiction"],
      -- (the contrapositive, for which the condition of the result does not hold in its proof: `Compile.commonConditions`)
      [w!"we", w!"argue", w!"by", w!"contraposition"], [w!"we", w!"proceed", w!"by", w!"contraposition"],
      [w!"the", w!"proof", w!"is", w!"by", w!"contraposition"], [w!"we", w!"prove", w!"the", w!"contrapositive"],
      [w!"we", w!"show", w!"the", w!"contrapositive"]] cs
    if done r then some .organizes else none
  -- `We argue by induction on $n$.`, `We argue by strong induction on $n$.`
  let kinds : List Codes := [w!"strong", w!"complete", w!"mathematical"]
  let unkind := (cs.zipIdx.filter fun (c, i) => !(match c, cs[i + 1]? with
    | .w w, some (.w u) => u == w!"induction" && kinds.contains w
    | _, _ => false)).map (·.1)
  let induction : Option Sent := do
    let r ← anyKw [[w!"we", w!"argue", w!"by", w!"induction", w!"on"], [w!"we", w!"proceed", w!"by", w!"induction", w!"on"],
      [w!"the", w!"proof", w!"is", w!"by", w!"induction", w!"on"], [w!"we", w!"use", w!"induction", w!"on"],
      [w!"by", w!"induction", w!"on"]] unkind
    match r with
    | .m [.id v] :: r' => if done r' then some (.inductionOn v) else none
    | _ => none
  -- `Then the following hold.` before a list whose items are sentences
  let announces : Option Sent := do
    let r ← anyKw announceWords cs
    if done r then some .organizes else none
  -- `For S⊆…, let $F_S$ denote the component of $F$ in its Hoeffding decomposition, that is, …`:
  -- the notation `F_S` of the field `hilbert`, which reads it for every kernel
  let hoeffNote : Option Sent := do
    let rec find : Nat → List Chunk → Option (List Chunk)
      | 0, _ => none
      | _, [] => none
      | f + 1, c :: r => match kw [w!"denote", w!"the", w!"component", w!"of"] (c :: r) with
        | some r' => some r'
        | none => find f r
    let r ← find cs.length cs
    let (_, r1) ← formula r
    let _ ← kw [w!"in", w!"its"] r1 >>= fun r2 => match r2 with
      | .w h :: .w d :: _ => if lower h == w!"hoeffding" && d == w!"decomposition" then some () else none
      | _ => none
    some .organizes
  -- `[For WORDS,] we use the WORDS $φ$ from the proof of Theorem~\ref{l}.`
  let usesFrom : Option Sent := do
    let r0 := match kw [w!"for"] cs with
      | some r => match r.dropWhile (fun c => match c with | .w _ | .p 39 | .p 45 => true | _ => false) with
        | .p 44 :: r' => r'
        | _ => cs
      | none => cs
    let r1 ← kw [w!"we", w!"use", w!"the"] r0
    let ws := r1.takeWhile (fun c => match c with | .w _ | .p 45 => true | _ => false)
    let (φ, r3) ← formula (r1.drop ws.length)
    let r4 ← kw [w!"from", w!"the", w!"proof", w!"of"] r3
    let r5 := match r4 with | .w _ :: r => r | _ => r4
    match r5 with
    | .r _ l :: r6 =>
      if done r6 then some (.usesFrom l (match φ with | .chain _ _ => some φ | _ => none)) else none
    | _ => none
  -- `Here $A_a$ is the ordinal sum of Section~\ref{sec:prelim}.`: a reminder of a definition
  let reminder : Option Sent := do
    let r ← kw [w!"here"] cs
    let (m, r1) ← formula r
    match m with
    | .chain _ _ => none
    | _ =>
    let r2 ← kw [w!"is", w!"the"] r1
    let ws := r2.takeWhile (fun c => match c with | .w v => v != w!"of" | .p 45 => true | _ => false)
    let r4 ← kw [w!"of"] (r2.drop ws.length)
    match r4 with
    | .w _ :: .r _ _ :: r5 => if done r5 then some .organizes else none
    | .r _ _ :: r5 => if done r5 then some .organizes else none
    | _ => none
  -- `Letting $\varepsilon\to0$ gives the claim.`, `$\varepsilon\to0$ gives the assertion.`
  let limitEnd : Option Sent := do
    let r := (kw [w!"letting"] cs).getD cs
    match r with
    | .m ts :: r1 => if !(ts.contains (.cmd w!"to")) then none else
      let r2 ← kw [w!"gives"] r1 <|> kw [w!"yields"] r1 <|> kw [w!"proves"] r1
      let r3 ← kw [w!"the", w!"claim"] r2 <|> kw [w!"the", w!"assertion"] r2 <|> kw [w!"the", w!"theorem"] r2
      if done r3 then some .organizes else none
    | _ => none
  cases <|> contra <|> induction <|> announces <|> hoeffNote <|> usesFrom <|> reminder <|> limitEnd

/-- Whether the gloss of a class, `Let $S$ denote the set of NOUNS, that is, GLOSS.`, is all that stands behind `that is`. The definition does not read a
gloss, so that a statement, an assumption or an introduction behind it would be left out (`…, and suppose that …`, `…, where …`). Only a reference may
follow, `…, and we refer to the literature for background`. -/
def glossAlone (np : List Chunk) : Bool :=
  let stop (c : Chunk) : Bool := match c with | .p 44 | .p 46 | .p 58 | .p 59 => true | _ => false
  let says : List Codes := [w!"suppose", w!"assume", w!"let", w!"where", w!"we", w!"fix", w!"define", w!"put", w!"if", w!"then", w!"hence", w!"thus",
    w!"therefore", w!"so", w!"since", w!"because", w!"while", w!"whereas", w!"but"]
  let gloss := np.takeWhile (!stop ·)
  !gloss.isEmpty && gloss.all (fun c => match c with | .w w => !says.contains (lower w) | _ => true) &&
  match np.drop gloss.length with
  | [] => true
  | _ :: r => match kw [w!"and", w!"we", w!"refer", w!"to"] r with
    | some r' => r'.all fun c => match c with | .w _ | .r _ _ => true | _ => false
    | none => false

def sentenceCore (cs : List Chunk) : Option Sent :=
  match descSent none cs with
  | some (.defDesc b s k np c _) =>
    some (.defDesc b s k np c (match notationSent cs with
      | some (.notation k' rhs) => some (k', rhs)
      | _ => none))
  | some s => some s
  | none =>
  match notationSent cs with
  | some s => some s
  | none =>
  match lettersSent cs <|> impliedSent cs <|> genericSent cs with
  | some s => some s
  | none =>
  match memberDef cs with
  | some s => some s
  | none =>
  match meaningSent cs with
  | some s => some s
  | none =>
  -- `[Since REASON,] we can find $c>0$ such that CLAUSE.`: as `Let $c>0$ be such that CLAUSE.`
  -- (a description in words before it, `Keeping …, spreading …, and moving …,`, is a reason)
  let finds : List (List Codes) := [[w!"we", w!"can", w!"find"], [w!"we", w!"may", w!"choose"],
    [w!"we", w!"can", w!"choose"], [w!"we", w!"may", w!"find"], [w!"we", w!"fix"], [w!"we", w!"choose"],
    [w!"we", w!"obtain"]]
  let skipDesc : List Chunk → Option (List Chunk) := fun cs0 =>
    let rec go : Nat → List Chunk → Option (List Chunk)
      | 0, _ => none
      | f + 1, cs => match anyKw finds cs with
        | some _ => some cs
        | none => match cs with
          | c :: r => if descChunk c || (match (c : Chunk) with | .p 44 | .r _ _ | .p 40 | .p 41 => true | _ => false)
              then go f r else none
          | [] => none
    go 96 cs0
  match (do
      let r0 ← skipDesc cs
      let r ← anyKw finds r0
      -- `a copula $C_\varepsilon\in\mathcal B$ such that CLAUSE`
      let r := match r with
        | .w a :: r' => if a == w!"a" || a == w!"an" then r' else r
        | _ => r
      let ws := r.takeWhile fun (c : Chunk) => match c with | .w v => v != w!"such" | _ => false
      if ws.isEmpty then none else
      let (np, r1) : List Chunk × List Chunk := match r.drop ws.length with
        | .m t :: r' => (ws ++ [Chunk.m t], r')
        | r' => (ws, r')
      if !(np.any fun (c : Chunk) => match c with | .m _ => true | _ => false) then none else
      let r2 ← kw [w!"such", w!"that"] r1
      let r2 := optPunct 44 r2
      let (cl, r3) ← suchThatClauses (fun r => thereIs r <|> clause r) r2
      if isEnd r3 then some (Sent.letSuchThatNP np cl) else none) with
  | some s => some s
  | none =>
  match (do
      let r0 := match kw [w!"since"] cs >>= wordsReason with
        | some r => optPunct 44 r
        | none => cs
      let r ← anyKw finds r0
      let (ts, r1) ← mathChunk r
      let (v, cond) ← match readFormula ts with
        | some (.id v) => some (v, none)
        | some (.chain (.id v) [rel]) => some (v, some (MT.chain (.id v) [rel]))
        | _ => none
      let r2 ← kw [w!"such", w!"that"] r1
      let r2 := optPunct 44 r2
      let (cl, r3) ← clause r2 <|> thereIs r2 <|> suchThatClauses (fun r => thereIs r <|> clause r) r2
      let cl := match cond with
        | some m => Clause.both [.fact m, cl]
        | none => cl
      if isEnd r3 then some (Sent.letSuchThat v cl []) else none) with
  | some s => some s
  | none =>
  let (topic, cs) := marker cs
  match tfae cs with
  | some ps => some (.claims topic [] ps)
  | none =>
  match notionDef cs with
  | some s => some s
  | none =>
  -- let $S$ denote the class of NOUNS, that is, NP.
  match kw [w!"let"] cs with
  | some r =>
    -- `Let $a,b,c$ be the side lengths of a triangle.` (`the sides of a triangle`, `the lengths
    -- of the sides of a triangle`): positive numbers with the triangle inequalities
    (do
      -- (the letters in one formula, `$a,b,c$`, or in three, `$a$, $b$, and $c$`)
      let (vs, r1) ← (do
          let (ts, r1) ← mathChunk r
          let parts := (Math.commaParts (ts.length + 1) 0 [] ts []).filter (!·.isEmpty)
          let vs ← parts.mapM (fun (p : List MTok) => match p with | [.id v] => some v | _ => none)
          if vs.length == 3 then some (vs, r1) else none) <|> (do
          let rec letters : Nat → List Chunk → List Codes → Option (List Codes × List Chunk)
            | 0, _, _ => none
            | f + 1, cs, acc => match cs with
              | .m [.id v] :: rest =>
                let rest' := ((punct 44 rest).getD rest)
                let rest' := (kw [w!"and"] rest').getD rest'
                if rest'.length == rest.length then some ((v :: acc).reverse, rest) else letters f rest' (v :: acc)
              | _ => none
          letters 4 r [])
      let [a, b, c] := vs | none
      let r2 ← kw [w!"be", w!"the", w!"side", w!"lengths", w!"of", w!"a", w!"triangle"] r1 <|>
        kw [w!"be", w!"the", w!"sides", w!"of", w!"a", w!"triangle"] r1 <|>
        kw [w!"be", w!"the", w!"lengths", w!"of", w!"the", w!"sides", w!"of", w!"a", w!"triangle"] r1
      if !isEnd r2 then none
      let lt (x y : MT) : MT := .chain x [(.lt, y)]
      let (x, y, z) := (MT.id a, MT.id b, MT.id c)
      some (.assumeAll [.every [a, b, c] (.id w!"\\mathbb{R}"),
        .ifCond (.conj [lt (.num 0) x, lt (.num 0) y, lt (.num 0) z, lt x (.add y z), lt y (.add x z), lt z (.add x y)])] [])) <|>
    -- `Let $Y$ be an integrable random variable [with [continuous] distribution function $F$]`
    (do
      let (ts, r1) ← mathChunk r
      let y ← match ts with | [.id v] => some v | _ => none
      let (integ, r2) ← (do let r' ← kw [w!"be", w!"an", w!"integrable", w!"random", w!"variable"] r1; some (true, r')) <|>
        (do let r' ← kw [w!"be", w!"a", w!"random", w!"variable"] r1; some (false, r'))
      let (df, cont, r3) : Option Codes × Bool × List Chunk :=
        match kw [w!"with", w!"continuous", w!"distribution", w!"function"] r2,
            kw [w!"with", w!"distribution", w!"function"] r2 with
        | some (.m [.id fv] :: r'), _ => (some fv, true, r')
        | _, some (.m [.id fv] :: r') => (some fv, false, r')
        | _, _ => (none, false, r2)
      if isEnd r3 then some (Sent.randomVar y integ df cont) else none) <|>
    -- `let $Z$ be uniformly distributed on $[0,1]$ [and defined on the same probability space]`
    (do
      let (ts, r1) ← mathChunk r
      let z ← match ts with | [.id v] => some v | _ => none
      let r2 ← kw [w!"be", w!"uniformly", w!"distributed", w!"on"] r1
      let (dom, r3) ← formula r2
      let r4 := (kw [w!"and", w!"defined", w!"on", w!"the", w!"same", w!"probability", w!"space"] r3).getD r3
      if isEnd r4 then some (Sent.uniformVar z dom) else none) <|>
    -- `Let $f:A\to B$ be given|defined by $f(x,y)=e$.`
    (do
      let (s, r1) ← sig r
      let r2 ← kw [w!"be", w!"given", w!"by"] r1 <|> kw [w!"be", w!"defined", w!"by"] r1
      let (pieces, ls, r3) ← defPieces 6 r2 [] []
      if isEnd (trailer r3) then some (.defBy s (pieces.map piecesDefeq) ls none) else none) <|>
    -- `Let $c>0$ be fixed.`, `Let $\gamma$ be fixed.`: as `Fix $c>0$.`
    (do
      let (ts, r1) ← mathChunk r
      let r2 ← kw [w!"be", w!"fixed"] r1
      let b ← fixBinder ts
      if isEnd r2 then some (.fix b [] []) else none) <|>
    -- `Let $0<\varepsilon\ll1$.`
    (do
      let (ts, r1) ← mathChunk r
      let b ← smallBinder ts
      if isEnd r1 then some (.assume b) else none) <|>
    -- `Let $x\in A$.`
    (do
      let (ts, r1) ← mathChunk r
      let (vs, d) ← binderMath ts
      if isEnd r1 then some (.assume (.every vs d)) else none) <|>
    -- `Let $c>0$.`: a condition, assumed for the rest of the result or proof
    (do
      let (ts, r1) ← mathChunk r
      let m ← readFormula ts
      if isEnd r1 && isCondition m then some (.assume (.ifCond m)) else none) <|>
    -- `Let $m$ be such that CLAUSE[, and let $X\coloneqq e$, …]`
    (do
      let (ts, r1) ← mathChunk r
      -- (`Let $c>0$ be such that …`: the condition is part of the property)
      let (v, cond) ← match readFormula ts with
        | some (.id v) => some (v, none)
        | some (.chain (.id v) [rel]) => some (v, some (MT.chain (.id v) [rel]))
        | _ => none
      let r2 ← kw [w!"be", w!"such", w!"that"] r1
      let r2 := optPunct 44 r2
      let (cl, r3) ← clause r2 <|> thereIs r2 <|> suchThatClauses (fun r => thereIs r <|> clause r) r2
      let cl := match cond with
        | some m => Clause.both [.fact m, cl]
        | none => cl
      let (bs, ds, r4) ← letMore 6 r3 [] []
      if isEnd r4 && bs.isEmpty then some (.letSuchThat v cl ds) else none) <|>
    -- `Let $a_n$ be a NP for every|each|all B.`: a family, one such object for each index
    (do
      let .m ts :: .w be :: .w art :: _ := r | none
      if be != w!"be" || !(art == w!"a" || art == w!"an") then none
      let (a, n, _) ← familyVar ts
      let k ← ((List.range r.length).filter fun i => match (r[i]? : Option Chunk), (r[i + 1]? : Option Chunk) with
        | some (.w fo), some (.w ev) => fo == w!"for" && (ev == w!"every" || ev == w!"each" || ev == w!"all")
        | _, _ => false).getLast?
      -- (the binder, like a comma, ends the noun phrase)
      -- (`a sequence of real numbers with $a_n\ge0$ for all $n\ge1$`: the noun is the family, and
      -- the binder is that of its condition)
      let says (ws : List Codes) : Bool := (r.take k).any fun c => match c with | .w w => ws.contains w | _ => false
      if says [w!"sequence", w!"sequences", w!"family"] && says [w!"with", w!"such", w!"satisfying", w!"where"] then none
      let (b, r1) ← binder ((r.drop k).filter (fun c => match c with | .p 46 => false | _ => true) ++ [.p 44])
      if !(match r1 with | [.p 44] => true | _ => false) then none
      let (obj, r2) ← letBinder (unIndex a n (r.take k) ++ [.p 46])
      if !isEnd r2 then none
      some (.letFamily b a n obj)) <|>
    -- `Let $C$ be a|an NP[, and let …]`, `Let $a,b\in A$, and let $X\coloneqq e$, ….`
    (do
      let (b1, r1) ← letBinder r
      let (bs, ds, r2) ← letMore 6 r1 [b1] []
      let isNoun := match b1 with | .noun _ | .many _ => true | _ => false
      if isEnd r2 && (isNoun || bs.length > 1 || !ds.isEmpty) then some (.assumeAll bs ds) else none) <|>
    -- `Let $X\coloneqq e$.`, `Let $h(k)=e$.`: as `set`
    constDefsOf none r <|>
    -- `Let DISPLAY denote the NAME, NAME, and NAME NOUNS.`
    (do
      let (items, ls, r1) ← defList 6 r [] []
      if items.isEmpty || !items.all isDefeq then none else
      let r2 ← kw [w!"denote", w!"the"] r1 <|> kw [w!"be", w!"the"] r1
      if r2.length < 2 || !isEnd (r2.drop (r2.length - 1)) then none else
      let np := r2.dropLast
      if !np.all (fun c => match c with | .w _ | .p 44 | .p 45 | .m _ => true | _ => false) then none else
      some (.defsNamed items ls np)) <|>
    -- `Let $f,g:A\to B$ be continuous, normalized by …, with derivatives DISPLAY.`
    (do
      let (ts, r1) ← mathChunk r
      let (names, dom, cod) ← namesSig ts
      let r2 ← kw [w!"be", w!"continuous"] r1
      let r3 ← punct 44 r2 >>= kw [w!"normalized", w!"by"]
      let (anchors, r4) ← anchorList 6 r3 []
      let r5 ← kw [w!"with", w!"derivatives"] r4
      let (m, ls, r6) ← display r5
      if isEnd r6 then some (.defDeriv none [] names dom cod anchors m ls) else none) <|>
    (do
    let (sym, r1) ← formula r
    let r2 ← kw [w!"denote", w!"the"] r1
    let r2 ← classOf r2
    -- `let $\mathcal F$ denote the class of functions $f:[0,1]\to\mathbb{R}$ with $φ$ and
    -- $ψ$.`: the class of the objects that a noun phrase with a variable describes
    let described := r2.any fun c => match c with | .m ts => isSig ts | _ => false
    if described && isEnd (r2.drop (r2.length - 1)) then some (.defClass sym [] r2.dropLast) else
    let (plural, r3) ← wordsUntil [] 6 r2 [] <|> (do
      let ws := r2.takeWhile (fun c => match c with | .w _ => true | _ => false)
      some (ws.filterMap (fun c => match c with | .w w => some w | _ => none), r2.drop ws.length))
    -- `let $S$ denote the class of NOUNS.`: a class of the vocabulary
    if isEnd r3 then some (.defClass sym plural []) else do
    let r4 ← punct 44 r3 >>= kw [w!"that", w!"is"] >>= punct 44
    let np := r4.dropLast
    if isEnd (r4.drop np.length) && glossAlone np then some (.defClass sym plural np) else none)
  | none =>
  -- `[We] denote by $S$ the class of NOUNS.`, `[We] denote the class of NOUNS by $S$.`
  let cs1 := (kw [w!"we"] cs).getD cs
  match kw [w!"denote", w!"by"] cs1, kw [w!"denote", w!"the"] cs1 with
  | some r, _ => do
    let (sym, r1) ← formula r
    let r2 ← kw [w!"the"] r1 >>= classOf
    let ws := r2.takeWhile (fun c => match c with | .w _ => true | _ => false)
    let plural := ws.filterMap (fun c => match c with | .w w => some w | _ => none)
    if isEnd (r2.drop ws.length) && !plural.isEmpty then some (.defClass sym plural []) else none
  | none, some r => do
    let r1 ← classOf r
    let ws := r1.takeWhile (fun c => match c with | .w v => v != w!"by" | _ => false)
    let plural := ws.filterMap (fun c => match c with | .w w => some w | _ => none)
    let r2 ← kw [w!"by"] (r1.drop ws.length)
    let (sym, r3) ← formula r2
    if isEnd r3 && !plural.isEmpty then some (.defClass sym plural []) else none
  | none, none =>
  -- define $sig$ by DISPLAY [and observe that $φ$ for every $x\in A$].
  match kw [w!"define"] cs with
  | some r => (do
    let (s, r1) ← sig r
    let r2 ← kw [w!"by"] r1
    let (pieces, ls, r3) ← defPieces 6 r2 [] []
    let pieces := pieces.map piecesDefeq
    if isEnd r3 then some (.defBy s pieces ls none)
    else do
      let r4 ← kw [w!"and", w!"observe", w!"that"] r3
      let (φ, r5) ← formula r4
      let r6 ← kw [w!"for", w!"every"] r5
      let (ts, r7) ← mathChunk r6
      let (vs, dom) ← binderMath ts
      if isEnd r7 then some (.defBy s pieces ls (some (φ, vs, dom))) else none) <|>
    constDefsOf none r
  | none =>
  match kw [w!"set"] cs <|> kw [w!"put"] cs <|> kw [w!"write"] cs <|> kw [w!"we", w!"set"] cs <|>
      kw [w!"we", w!"put"] cs <|> kw [w!"let", w!"us", w!"set"] cs <|> kw [w!"we", w!"write"] cs <|>
      kw [w!"we", w!"therefore", w!"set"] cs <|> kw [w!"we", w!"therefore", w!"define"] cs <|>
      kw [w!"we", w!"therefore", w!"put"] cs <|> kw [w!"we", w!"define"] cs with
  | some r => constDefsOf none r
  | none =>
  -- fix $B$ [and define|set|put DEFS].
  match kw [w!"fix"] cs with
  | some r =>
    -- `Fix a sufficiently large $R$.`, `Fix a sufficiently small $\eta>0$.`
    (do
      let r1 ← kw [w!"a"] r <|> kw [w!"an"] r
      let (b, r2) ← sufficientBinder r1
      if isEnd r2 then some (.fix b [] []) else none) <|>
    -- `Fix an integer $k\ge3$ and $\lambda>0$.`
    (do
      let r1 ← kw [w!"a"] r <|> kw [w!"an"] r
      let k ← r1.zipIdx.findSome? fun (c, i) => match c, r1[i + 1]? with
        | .w w, some (.m _) => if w == w!"and" then some i else none
        | _, _ => none
      let np := r1.take k
      if np.isEmpty || np.any (fun c => match c with | .p 44 | .p 46 => true | _ => false) then none else
      let (bs, r2) := moreAnd (shallowVars (.noun np)) 4 (r1.drop k) []
      if bs.isEmpty || !isEnd r2 then none else
      some (.fix (.many (.noun np :: bs)) [] [])) <|>
    -- `Fix an integer $k\ge3$.`
    (do
      let r1 ← kw [w!"a"] r <|> kw [w!"an"] r
      let np := r1.takeWhile (fun c => match c with | .p 46 | .p 44 => false | _ => true)
      if np.isEmpty || !isEnd (r1.drop np.length) then none else
      some (.fix (.noun np) [] [])) <|> do
    let (ts, r1) ← mathChunk r
    let b ← fixBinder ts
    if isEnd r1 then some (.fix b [] []) else
    -- `Fix $a>0$, $b\in A$ and $c$.`: several binders
    let rec more : Nat → List Chunk → List Bind → List Bind × List Chunk
      | 0, r, acc => (acc.reverse, r)
      | f + 1, r, acc =>
        match (do
            let r' ← kw [w!"and"] r <|> (do let r'' ← punct 44 r; some ((kw [w!"and"] r'').getD r''))
            let (ts', r2) ← mathChunk r'
            let b' ← fixBinder ts'
            some (b', r2)) with
        | some (b', r2) => more f r2 (b' :: acc)
        | none => (acc.reverse, r)
    let (bs, rb) := more 6 r1 []
    if !bs.isEmpty && isEnd rb then some (.fix (.many (b :: bs)) [] []) else do
    let r2 ← kw [w!"and"] r1
    let r3 ← kw [w!"define"] r2 <|> kw [w!"set"] r2 <|> kw [w!"put"] r2
    let (items, ls, r4) ← defList 6 r3 [] []
    if isEnd (trailer r4) && !items.isEmpty && items.all isDefeq then some (.fix b items ls) else none
  | none =>
  -- `The boundary of the region is described by the function $\Phi:[-1,1]\to[-1,1]$ given by
  -- DISPLAY[, which satisfies $φ$ for every $r\in[-1,1]$].`: as `Define $sig$ by DISPLAY [and
  -- observe that …]`; the words before the function describe it
  match (do
      let i ← cs.findIdx? fun (c : Chunk) => match c with | .m ts => isSig ts | _ => false
      let pre := cs.take i
      if pre.length < 2 || pre.length > 16 || !pre.all (fun (c : Chunk) => match c with | .w _ | .p 45 => true | _ => false) then none
      if !(match pre.getLast? with
          | some (.w w) => w == w!"function" || w == w!"map" || w == w!"mapping"
          | _ => false) then none
      let (sg, r1) ← sig (cs.drop i)
      let r2 ← kw [w!"given", w!"by"] r1 <|> kw [w!"defined", w!"by"] r1
      let (pieces, ls, r3) ← defPieces 6 r2 [] []
      let pieces := pieces.map piecesDefeq
      if isEnd r3 then some (Sent.defBy sg pieces ls none)
      else do
        let r4 ← kw [w!"which", w!"satisfies"] (optPunct 44 r3)
        let (φ, r5) ← formula r4
        let r6 ← kw [w!"for", w!"every"] r5 <|> kw [w!"for", w!"all"] r5
        let (ts, r7) ← mathChunk r6
        let (vs, dom) ← binderMath ts
        if isEnd r7 then some (Sent.defBy sg pieces ls (some (φ, vs, dom))) else none) with
  | some s => some s
  | none =>
  -- `The copulas $M(u,v)\coloneqq…$, $W(u,v)\coloneqq…$, and $\Pi(u,v)\coloneqq uv$ describe
  -- comonotonicity, countermonotonicity, and independence, respectively.`: as `Let DEFS
  -- denote the NAME, NAME, and NAME NOUNS.`
  match (do
      let r ← kw [w!"the"] cs
      let ws := r.takeWhile (fun (c : Chunk) => match c with | .w _ | .p 45 => true | _ => false)
      if ws.isEmpty || ws.length > 3 then none
      let (items, ls, r1) ← defList 6 (r.drop ws.length) [] []
      if items.isEmpty || !items.all isDefeq then none
      let r2 ← kw [w!"describe"] r1 <|> kw [w!"describes"] r1 <|> kw [w!"represent"] r1 <|>
        kw [w!"represents"] r1 <|> kw [w!"model"] r1 <|> kw [w!"models"] r1 <|>
        kw [w!"correspond", w!"to"] r1 <|> kw [w!"corresponds", w!"to"] r1
      if !(r2.getLast? matches some (.p 46)) then none
      let body := r2.dropLast
      let body := match body.reverse with
        | .w w :: .p 44 :: rest => if w == w!"respectively" then rest.reverse else body
        | .w w :: rest => if w == w!"respectively" then rest.reverse else body
        | _ => body
      if body.isEmpty || !body.all (fun (c : Chunk) => match c with | .w _ | .p 44 | .p 45 => true | _ => false) then none
      some (Sent.defsNamed items ls (body ++ ws))) with
  | some s => some s
  | none =>
  -- We say that a N $x$ is PHRASE of a ADJ $sig$ if $φ$ for all $u,v\in A$.
  match kw [w!"we", w!"say", w!"that", w!"a"] cs with
  | some r => do
    let (sbj, r1) ← chunksUntil [w!"is"] r []
    let r2 ← kw [w!"is"] r1
    let (phrase, r3) ← wordsUntil [w!"of"] 8 r2 []
    let r4 ← kw [w!"of", w!"a"] r3 <|> kw [w!"of", w!"an"] r3
    let (o, r5) ← chunksUntil [w!"if"] r4 []
    let r6 ← kw [w!"if"] r5
    let (φ, r7) ← formula r6
    let r8 ← kw [w!"for", w!"all"] r7
    let (ts, r9) ← mathChunk r8
    let (vs, dom) ← binderMath ts
    if isEnd r9 then some (.weSay sbj phrase o φ vs dom) else none
  | none =>
  -- NAME is denoted by $S$.
  match chunksUntil [w!"is"] cs [] with
  | some (name, r) =>
    match kw [w!"is", w!"denoted", w!"by"] r with
    | some r1 => do
      let (s, r2) ← formula r1
      if isEnd r2 then some (.denotedBy name s) else none
    | none => claimsOrDefs topic cs
  | none => claimsOrDefs topic cs
where
  /-- `$S$ be NP[, where $sig$ is given by DISPLAY].` -/
  letBe (b : Bind) (sets : List MT) (cs : List Chunk) : Option Sent := do
    let (sym, r1) ← formula cs
    let r2 ← kw [w!"be"] r1
    let np := r2.takeWhile (fun c => match c with | .p 46 | .p 44 => false | _ => true)
    let r3 := r2.drop np.length
    if isEnd r3 then some (.defSteps b sets sym np none)
    else do
      let r4 ← punct 44 r3 >>= kw [w!"where"]
      let (sg, r5) ← sig r4
      let r6 ← kw [w!"is", w!"given", w!"by"] r5
      let (m, ls, r7) ← display r6
      if isEnd r7 then some (.defSteps b sets sym np (some (sg, m, ls))) else none
  /-- The pieces of a definition, separated by `,` and `, and`. -/
  defPieces : Nat → List Chunk → List DefPiece → List Codes → Option (List DefPiece × List Codes × List Chunk)
    | 0, _, _, _ => none
    | f + 1, cs, acc, ls => do
      let (p, ls', r) ← (do
          -- on $D$, parametrically by DISPLAY
          let r1 ← kw [w!"on"] cs
          let (d, r2) ← formula r1
          let r3 ← punct 44 r2
          let r4 ← kw [w!"parametrically", w!"by"] r3
          let (m, ls', r5) ← display r4
          some (DefPiece.param d m, ls', r5)) <|>
        (do let (m, ls', r1) ← display cs; some (DefPiece.formula m, ls', r1)) <|>
        (do let (m, r1) ← formula cs; some (DefPiece.formula m, [], r1))
      let acc := p :: acc
      let ls := ls ++ ls'
      match punct 44 r with
      | some r' =>
        match kw [w!"and"] r' with
        | some r'' =>
          if (kw [w!"observe"] r'').isSome then some (acc.reverse, ls, r)
          else defPieces f (optPunct 44 r'') acc ls
        | none => defPieces f r' acc ls
      | none =>
        match kw [w!"and"] r with
        | some r' =>
          if (kw [w!"observe"] r').isSome then some (acc.reverse, ls, r)
          else defPieces f (optPunct 44 r') acc ls
        | none => some (acc.reverse, ls, r)
  claimsOrDefs (topic : Topic) (cs : List Chunk) : Option Sent :=
    -- `Since $φ$ [and $ψ$], [it follows that] CLAUSES.`: the reasons are claims too
    match kw [w!"since"] cs with
    | some r =>
      (do
        let (facts, r1) ← sinceFacts 4 r []
        let r2 ← punct 44 r1
        let (_, r3) := marker r2
        some (.claims topic [] (← clauses 24 r3 (facts.map fun m => ({ cites := [], clause := .fact m } : CClause)).reverse))) <|>
      (do
        -- `Since the pairs $(U_i,V_i)$ are independent, CLAUSES`: a reason in words, whose
        -- formulas state nothing (no relation), asserts nothing, as after the claims
        let r1 ← wordsReason r
        let r2 ← punct 44 r1
        let (_, r3) := marker r2
        let rest ← clauses 24 r3 []
        some (.claims topic [] rest))
    | none =>
    match binder cs with
    | some (b, r) =>
      -- `For every $r\in(-1,1)$ and $s\coloneqq e$, CLAUSES`: definitions with the binder,
      -- made with the first clause
      let (bdefs, r) := binderDefs 4 r []
      -- `For every NP there is …` needs no comma
      -- (`For B there is …`, `For B set …`: the comma is optional before a verb)
      let r := match r with
        | .w w :: _ =>
          let w := lower w
          if verbAfterBinder w then Chunk.p 44 :: r else r
        | _ => r
      match (punct 44 r).map fun r1 => (kw [w!"then"] r1).getD r1 with
      | some r1 =>
        match descSent (some b) r1 with
        | some s => some s
        | none =>
        -- For B, let $S$ denote NP.
        match kw [w!"let"] r1 with
        | some r2 =>
          (do
            let (s, r3) ← formula r2
            let r4 ← kw [w!"denote"] r3
            let np := r4.takeWhile (fun c => match c with
              | .p 46 => false | .w v => v != w!"from" | _ => true)
            let rest := trailer (r4.drop np.length)
            if isEnd rest then some (.letDenote b s np) else none) <|>
          -- For B, let $a_n$ be a NP.: a family, one such object for each index
          (do
            let .m ts :: .w be :: .w art :: _ := r2 | none
            if be != w!"be" || !(art == w!"a" || art == w!"an") then none
            let (a, n, _) ← familyVar ts
            let (obj, r3) ← letBinder (unIndex a n r2)
            if !isEnd r3 then none
            some (.letFamily b a n obj)) <|>
          letBe b [] r2 <|>
          -- For B, let $h(k)=e$.: as `set`
          constDefsOf (some b) r2
        | none =>
        -- For B, define $f_b:A\to B$ by DISPLAY.
        match (do
            let r2 ← kw [w!"define"] r1
            -- (`define the corresponding rank map $\zeta_c:[0,1]\to[0,1]$ by`: the words name
            -- the map)
            let r2 := match r2 with
              | .w t :: rest =>
                let ws := rest.takeWhile (fun (c : Chunk) => match c with | .w _ | .p 45 => true | _ => false)
                if t == w!"the" && ws.length ≤ 6 && (match rest.drop ws.length with
                    | .m ts :: _ => isSig ts | _ => false) then rest.drop ws.length else r2
              | _ => r2
            let (sg, r3) ← sig r2
            let r4 ← kw [w!"by"] r3
            let (pieces, ls, r5) ← defPieces 6 r4 [] []
            if isEnd (trailer r5) then some (Sent.defByFamily b sg pieces ls) else none) with
        | some st => some st
        | none =>
        -- For B, set $X\coloneqq e$ and let $S$ be NP[, where …].
        match kw [w!"set"] r1 <|> kw [w!"write"] r1 <|> kw [w!"put"] r1 <|> kw [w!"we", w!"set"] r1 <|>
            kw [w!"we", w!"put"] r1 <|> kw [w!"we", w!"write"] r1 <|> kw [w!"define"] r1 <|>
            kw [w!"we", w!"define"] r1 with
        | some r2 =>
          -- `we write $C^\top(u,v)\coloneqq C(v,u)$ for the transpose of $C$`: the name is
          -- not read
          let r2' := r2
          let r2 := match r2 with
            | .m ts :: r3 =>
              let named := (kw [w!"for", w!"the"] r3 <|> kw [w!"for", w!"its"] r3).isSome &&
                (r3.getLast? matches some (.p 46)) && r3.dropLast.all (fun c => match c with
                  | .w _ | .p 45 => true
                  | .m t => (match readFormula t with | some (.id _) => true | _ => false)
                  | _ => false) &&
                (match readFormula ts with | some m => isDefeq m | none => false)
              if named then [Chunk.m ts, .p 46] else r2
            | _ => r2
          -- (an operation on the binder's variable keeps its name: `its transpose` is then
          -- read)
          let namedOp : Option Sent := match r2', r2 with
            | .m ts :: r3, [.m _, .p 46] =>
              match readFormula ts with
              | some m =>
                let onVar := match m with
                  | .chain (.app h _) _ | .chain h _ => (match h with
                    | .sup (.id _) (.id _) | .hat (.id _) | .sup (.sub (.id _) (.num _)) (.id _) => true
                    | _ => false)
                  | _ => false
                let name := (r3.drop 2).filterMap fun (c : Chunk) => match c with | .w w => some w | _ => none
                if onVar && !name.isEmpty then some (.defIs b [⟨name, m, []⟩]) else none
              | none => none
            | _, _ => none
          if let some sn := namedOp then some sn else
          (do
          let (m, r3) ← formula r2
          let r4 ← kw [w!"and", w!"let"] r3
          letBe b [m] r4) <|> derivAfterSet b r2 <|> constDefsOf (some b) r2
        | none =>
        -- For B, the NAME $sig$ reads DISPLAY.
        match defReads b r1 with
        | some s => some s
        | none =>
        -- For B, the NAME is DEF (, and the NAME is DEF)*.
        match defItems 4 r1 [] with
        | some items => some (.defIs b items)
        | none => do
          -- For B, (For B,)* CLAUSES.
          let (bs, r2) ← moreBinders 3 r1 [b]
          -- (`For B, we have CLAUSES`: words that join the binder to its clause)
          let r2 := (kw [w!"we", w!"have", w!"that"] r2 <|> kw [w!"we", w!"have"] r2 <|>
            kw [w!"one", w!"has"] r2 <|> kw [w!"it", w!"holds", w!"that"] r2).getD r2
          -- `For B, since $φ$, $ψ$, and $χ$, we obtain DISPLAY`: the reasons are claims too
          let sincePart : Option (List CClause × List Chunk) := do
            let r ← kw [w!"since"] r2
            let (facts, r1) ← sinceFacts 4 r []
            let r3 ← punct 44 r1
            let r3 := (kw [w!"we", w!"obtain"] r3 <|> kw [w!"we", w!"have"] r3 <|> kw [w!"we", w!"get"] r3).getD r3
            some (facts.map (fun m => ({ cites := [], clause := .fact m } : CClause)), r3)
          let (pre, r2) := sincePart.getD ([], r2)
          -- (`For B, the function $q_t$ takes the values …, so CLAUSES`: the description asserts
          -- nothing)
          let (topic, cs) ← claimsAfter topic r2 true
          let cs := pre ++ cs
          let cs := match cs with
            | c :: rest => { c with defs := bdefs ++ c.defs } :: rest
            | [] => []
          some (.claims topic bs cs)
      | none => none
    | none =>
      (do
        let items ← defItems 4 cs []
        let ds := items.flatMap fun it => match it.defn with | .conj xs => xs | m => [m]
        if ds.all isDefeq then some (.constDefs none ds (items.flatMap (·.labels))) else none) <|>
      (do
        let (topic, cs) ← claimsAfter topic cs
        some (.claims topic [] cs))
  /-- `CLAUSES`, or `WORDS, so CLAUSES`, where the reading leaves the words out (`Topic.words`). `front`: behind a binder. -/
  claimsAfter (topic : Topic) (cs : List Chunk) (front : Bool := false) : Option (Topic × List CClause) :=
    let described : Option (Topic × List CClause) :=
      if topic != .none then none else (descSo cs front >>= fun r => clauses 24 r []).map (Topic.words, ·)
    -- (`The number $c$ is the distance from $b$ to $1$, so …`: a noun that says nothing, and words that no form of a clause reads)
    let first : Bool := match nounSubject cs with
      | some (said, _) => said.isEmpty && (clause2Core cs).isNone
      | none => false
    match (if first then described else none) with
    | some res => some res
    | none => match clauses 24 cs [] with
      | some cls => some (topic, cls)
      | none => described
  /-- `and $s\coloneqq e$` after a binder: definitions made with the sentence's binders. -/
  binderDefs : Nat → List Chunk → List MT → List MT × List Chunk
    | 0, cs, acc => (acc.reverse, cs)
    | f + 1, cs, acc =>
      match kw [w!"and"] cs >>= formula with
      | some (m, r) => if isDefeq m then binderDefs f r (m :: acc) else (acc.reverse, cs)
      | none => (acc.reverse, cs)
  /-- `$φ$[, $ψ$] [and $χ$]` before the comma of `since`. -/
  sinceFacts : Nat → List Chunk → List MT → Option (List MT × List Chunk)
    | 0, _, _ => none
    | f + 1, cs, acc => do
      let (m, r) ← formula cs
      -- `$φ$ for $u\in[0,1]$`: for every `u`
      let (m, r) := match kw [w!"for"] r >>= (fun r' => mathChunk ((kw [w!"all"] r' <|> kw [w!"every"] r').getD r')) with
        | some (ts, r') => match binderMath ts with
          | some (vs, d) => (MT.quant true vs d m, r')
          | none => (m, r)
        | none => (m, r)
      let acc := m :: acc
      match kw [w!"and"] r with
      | some r' => sinceFacts f r' acc
      | none =>
        match r with
        | .p 44 :: .m t :: r' => sinceFacts f (.m t :: r') acc
        | .p 44 :: .w a :: .m t :: r' => if a == w!"and" then sinceFacts f (.m t :: r') acc else some (acc.reverse, r)
        | _ => some (acc.reverse, r)
  /-- `set DEFS, and define continuous functions $f,g:A\to B$ by ANCHORS, and DISPLAY.` -/
  derivAfterSet (b : Bind) (cs : List Chunk) : Option Sent := do
    let (items, _, r1) ← defList 6 cs [] []
    if !items.all isDefeq then none else
    let r2 ← (punct 44 r1 >>= kw [w!"and"]) <|> kw [w!"and"] r1
    let r3 ← kw [w!"define", w!"continuous", w!"functions"] r2
    let (ts, r4) ← mathChunk r3
    let (names, dom, cod) ← namesSig ts
    let r5 ← kw [w!"by"] r4
    let (anchors, r6) ← anchorList 6 r5 []
    let (m, ls, r7) ← display r6
    if isEnd r7 then some (.defDeriv (some b) items names dom cod anchors m ls) else none
  defReads (b : Bind) (cs : List Chunk) : Option Sent := do
    let r ← kw [w!"the"] cs
    let (name, r1) ← wordsUntil [] 6 r [] <|> (do
      let ws := r.takeWhile (fun c => match c with | .w _ => true | _ => false)
      some (ws.filterMap (fun c => match c with | .w w => some w | _ => none), r.drop ws.length))
    let (s, r2) ← sig r1
    let r3 ← kw [w!"reads"] r2
    let (m, ls, r4) ← display r3
    if isEnd r4 then some (.defReads b name s m ls) else none
  defItems : Nat → List Chunk → List DefItem → Option (List DefItem)
    | 0, _, _ => none
    | f + 1, cs, acc => do
      let (it, r) ← defItem cs
      let r := trailer r
      if isEnd r then some (it :: acc).reverse
      else do
        let r' ← punct 44 r >>= kw [w!"and"]
        defItems f r' (it :: acc)
  moreBinders : Nat → List Chunk → List Bind → Option (List Bind × List Chunk)
    | 0, cs, acc => some (acc.reverse, cs)
    | f + 1, cs, acc =>
      match binder cs with
      | some (b, r) =>
        -- (`For B, if $φ$, then CLAUSES`)
        match punct 44 r with
        | some r' => moreBinders f ((kw [w!"then"] r').getD r') (b :: acc)
        | none =>
          -- (`If $φ$, then for every $\varepsilon>0$ there is …`: no comma before `there`)
          match r with
          | .w w :: _ => if w == w!"there" then some ((b :: acc).reverse, r) else some (acc.reverse, cs)
          | _ => some (acc.reverse, cs)
      | none => some (acc.reverse, cs)

/-- The words in front of a list and its items. An item is what stands between two markers of
the list, without its label and its final comma, semicolon or `and`. Words that only announce
the list (`the following hold:`) are dropped. -/
def listParts (cs : List Chunk) : Option (List Chunk × List (List Chunk)) :=
  let isX (c : Chunk) : Bool := match c with | .x => true | _ => false
  if !cs.any isX then none else
  match listItems cs [] [] with
  | pre :: rest =>
    let tail := rest.getLast?.getD []
    -- (the option of the list, `[(i)]`, and the label of an item)
    let unlabel (it : List Chunk) : List Chunk := match it with
      | .p 91 :: r => (r.dropWhile (fun (c : Chunk) => match c with
          | .p 93 => false | .w _ | .p _ => true | _ => false)).drop 1
      | _ => it
    let clean (it : List Chunk) : List Chunk :=
      let it := unlabel it
      let it := match it.reverse with
        | .w a :: .p 44 :: r => if a == w!"and" then r.reverse else it
        | .w a :: r => if a == w!"and" then r.reverse else it
        | _ => it
      match it.reverse with
      | .p c :: r => if c == 59 || c == 46 || c == 44 then r.reverse else it
      | _ => it
    let items := (rest.dropLast.map clean).filter (!·.isEmpty)
    if items.isEmpty then none else
    -- (a list ends its sentence, or the sentence ends after it)
    if !(tail.isEmpty || isEnd tail) then none else
    let pre : List Chunk := match pre.reverse with
      | .p 58 :: r => r.reverse
      | _ => pre
    let pre : List Chunk := match announceWords.find? (fun a => pre.length ≥ a.length &&
        (kw a (pre.drop (pre.length - a.length))).any (·.isEmpty)) with
      | some a => pre.take (pre.length - a.length)
      | none => pre
    some (pre, items)
  | [] => none

/-- Whether the words in front of a list count its items: `at least one of`. -/
def countsItems (pre : List Chunk) : Bool := pre.getLast?.any (fun (c : Chunk) => match c with | .w w => w == w!"of" | _ => false)

/-- A sentence that runs through a list (`Then \begin{enumerate}[(i)] \item $φ$, $ψ$,
\item $χ$. \end{enumerate}`): the same sentence with its items one after the other,
joined by `, and`. -/
def joinList (cs : List Chunk) : Option (List Chunk) :=
  match listParts cs with
  | some (pre, items) =>
    -- (`at least one of the following holds: \item $x>1$ and $x<5$; \item $x<-1$`: an item is one of the statements that are counted, `$(x>1)\land(x<5)$`)
    let rec one : Nat → List Chunk → Option (List MTok)
      | 0, _ => none
      | _ + 1, [.m ts] => some ts
      | f + 1, .m ts :: .w a :: r =>
        if a == w!"and" then (one f r).map fun us => [.sym 40] ++ ts ++ [.sym 41, .cmd w!"land", .sym 40] ++ us ++ [.sym 41] else none
      | _, _ => none
    let counted : Bool := countsItems pre
    let whole := items.filterMap fun it => (one (it.length + 1) it).map fun ts => [Chunk.m ts]
    if counted && whole.length != items.length then none else
    let items := if counted then whole else items
    let joined := items.foldl (fun acc it => if acc.isEmpty then it else acc ++ [.p 44, .w w!"and"] ++ it) []
    some (pre ++ joined ++ [.p 46])
  | none => none

/-- Whether a statement behind others has a condition of its own (`Compile.laterIfC`). -/
def Clause.conditional : Clause → Bool
  | .ifThen _ (.scoped (.chain _ [(.eq, _)]) [] none none) => false
  | .ifThen .. | .ifClause .. => true
  | _ => false

/-- `If $n$ is even, then $n\ne1$, and $n\ne3$.`: a condition in front of the first statement of a sentence is one of each, unless a later one has
its own. -/
def handsOn (cls : List CClause) : Bool := match cls with
  | c :: rest => (c.clause matches .ifThen .. | .ifClause ..) && !rest.isEmpty && !rest.any (·.clause.conditional)
  | [] => false

/-- The statements of a sentence, each with the condition that the first one hands on. -/
def eachUnderFirst (cls : List CClause) : List CClause := if !handsOn cls then cls else match cls with
  | c :: rest => c :: rest.map fun k => { k with clause := match c.clause with
      | .ifClause h _ => .ifClause h k.clause
      | .ifThen φ _ => .ifThen φ k.clause
      | _ => k.clause }
  | [] => []

/-- `Then the following hold: \item For every $x>1$ we have $x^2>1$. \item If $x<5$, then
$x>0$.`: an item is a sentence of its own, and its range or its condition does not hold in the
next one. `s` is the reading of the items one after the other (`joinList`). It stays if each of
its statements stands under the same binders as in the sentence that the words in front of the
list make with that item alone, `one`. Otherwise the statements are those of these sentences. -/
def itemsApart (one : List Chunk → Option Sent) (cs : List Chunk) (s : Sent) : Option Sent :=
  match s, listParts cs with
  | .claims t bs cls, some (pre, items) =>
    let word (c : Chunk) : Codes := match c with | .w w => lower w | _ => []
    -- (a range or a condition in front of the statement of the item)
    let ranged : List Bool := items.map fun it =>
      (it.takeWhile fun (c : Chunk) => match c with | .m _ | .d _ _ => false | _ => true).any fun c =>
        [w!"for", w!"every", w!"each", w!"all", w!"any", w!"no", w!"some", w!"if", w!"whenever", w!"when", w!"given",
          w!"unless", w!"provided", w!"under", w!"with"].contains (word c)
    -- (`the following are equivalent`, `exactly one of the following two assertions holds`: the items are parts of one statement)
    let conditioned : Bool := cls.any (·.clause.fronts 8 != 0)
    if items.length < 2 || countsItems pre || pre.any (fun c => word c == w!"following") || !ranged.any id ||
      (bs.isEmpty && cls.length ≥ items.length && !conditioned) then some s else
    -- (a condition in front of the statement of an item stands in that statement, as it does where the item is a later one)
    let under (b : Bind) (c : CClause) : CClause := match b with
      | .ifCond φ | .hyp (.ifCond φ) =>
        { c with binds := [], clause := .ifThen φ (c.binds.foldr (fun (b : Bind) (k : Clause) => .under b k) c.clause) }
      | b => { c with binds := b :: c.binds }
    let read (cs : List Chunk) (skip : Nat) : Option (List CClause) := match one cs with
      | some (.claims t' bs' cls') =>
        -- (`If $n$ is an even integer, …` in front of a sentence: a condition on `n`, or a new `n`)
        if t' != t || bs'.any (fun (b : Bind) => match b with | .hyp (.ifCond _) => false | .hyp _ => true | _ => false) ||
          (cls'.take skip).any (·.clause.fronts 8 != 0) then none else
        some ((eachUnderFirst (cls'.drop skip)).map fun c => bs'.foldr under c)
      | _ => none
    -- (behind another statement such a condition is one of its own statement)
    let own (it : List Chunk) : Option (List CClause) := (read (pre ++ it ++ [.p 46]) 0).or
      (read (pre ++ [.m [.digit 0, .sym 61, .digit 0], .p 44, .w w!"and"] ++ it ++ [.p 46]) 1)
    let sents := items.map own
    let all := sents.flatMap (·.getD [])
    -- (`If $x>1$, then the following hold: \item $x^2>1$. \item If $x<5$, then $x>0$.`: the condition in front of the list is one of each item. In the
    -- sentence with the items one after the other, it is none of a statement with a condition of its own.)
    let under? : Bool := pre.any fun c => [w!"if", w!"whenever", w!"when", w!"unless", w!"provided", w!"given", w!"suppose", w!"assume",
      w!"assuming"].contains (word c)
    let later : Bool := (cls.drop 1).any (·.clause.conditional)
    -- (`Every real number $x$ satisfies \item $x^2\ge0$; \item …`, `There is a real number $c$ such that \item …`: the items share an object. The
    -- range of one of them would hold in the next one: only the last one may have a range.)
    -- (`\item $A$. \item If $B$, then $C$. \item $D$.`: in the sentence with the items one after the other, `$D$` stands under the condition, `heldOn`)
    let held : Bool := (items.drop 1).dropLast.any fun it => it.head?.any fun c => [w!"if", w!"for"].contains (word c)
    if sents.any (·.isNone) || all.length != cls.length then
      (if !held && !under? && ((bs.isEmpty && cls.length == items.length && !handsOn cls) ||
        !(ranged.dropLast.any id || (cls.length != items.length && conditioned) || (later && !bs.all fun (b : Bind) => b matches .noun _))) then some s
        else none) else
    let led (cls : List CClause) : Bool := cls.length ≥ 2 && cls.head?.any fun c => c.clause matches .ifThen .. | .ifClause ..
    -- (behind a first item with a range, the binders of the sentence are those of this item)
    if !under? && !led cls && (bs.isEmpty || (ranged.head? != some true && !later)) && (all.zip cls).all fun (a, c) =>
        a.binds.length + a.clause.fronts 8 == bs.length + c.binds.length + c.clause.fronts 8 && c.clause.fronts 8 ≤ a.clause.fronts 8 then some s
    -- (`Compile` takes a condition in front of the first statement for one of the sentence, whose letters are those of the later statements: that of an
    -- item stays inside its statement)
    else some (.claims t [] (if !led all then all else match all with
      | c :: rest => { c with clause := .both [c.clause] } :: rest
      | [] => []))
  | _, _ => some s

/-- `Every NP satisfies CLAUSES` as `For every NP, CLAUSES` (several statements about each
object of the noun phrase: `Every copula $C$ satisfies $φ$, $ψ$, and $χ$.`). -/
def everySatisfies (cs : List Chunk) : Option (List Chunk) := do
  let r ← kw [w!"every"] cs
  let (np, r1) ← chunksUntil [w!"satisfies", w!"obeys"] r []
  let r2 ← kw [w!"satisfies"] r1 <|> kw [w!"obeys"] r1
  -- (`every divisor of $a$ satisfies $a>1$`: `a` is not the letter of the noun phrase)
  if ((npFormula np).map (·.2)).getD false then none
  -- (`every $x\in A$ satisfies $x<2$, and $a>1$`: the statement after the comma is not about each such object)
  if (clauseApart (npLetters np) r2).isSome then none
  some ([.w w!"for", .w w!"every"] ++ np ++ [.p 44] ++ r2)

/-- `All NOUNS … are ADJ` (`All eigenvalues of $A$ are real.`, `All primes greater than $2$
are odd.`) as `Every NOUNS … is ADJ`: each of them (not with words said of them together,
`distinct`, `pairwise coprime`, `equal`). -/
def allAreSent (cs : List Chunk) : Option (List Chunk) := do
  let r ← kw [w!"all"] cs
  let r := (kw [w!"the"] r).getD r
  let (np, r1) ← chunksUntilV [w!"are"] r []
  let r2 ← kw [w!"are"] r1
  -- (it begins with a word, or with the formula of an adjective, `all $\tau$-open sets`)
  let wordHead : Bool := match np with
    | .w _ :: _ | .m _ :: .p 45 :: .w _ :: _ => true
    | _ => false
  if np.isEmpty || !wordHead then none
  let together := [w!"distinct", w!"equal", w!"consecutive", w!"coprime", w!"pairwise", w!"different", w!"collinear",
    w!"concurrent", w!"disjoint", w!"independent", w!"identically", w!"orthogonal", w!"mutually", w!"relatively",
    w!"same", w!"comparable", w!"congruent", w!"similar", w!"isomorphic", w!"conjugate", w!"equivalent", w!"parallel",
    w!"perpendicular", w!"adjacent", w!"linearly", w!"all", w!"both"]
  -- (`equal to $1$`, `coprime to $n$`, `orthogonal to $v$`: of each)
  let joint := r2.zipIdx.any fun (c, i) => match c with
    | .w w => together.contains w && !(match r2[i + 1]? with
      | some (.w x) => [w!"to", w!"from", w!"of", w!"with"].contains x
      | _ => false)
    | _ => false
  if joint then none
  some ([.w w!"every"] ++ np ++ [.w w!"is"] ++ r2)

/-- `Every NP has a NOUN …` as `For every NP $x$, $x$ has a NOUN …` (`Every bounded
sequence of real numbers has a convergent subsequence.`): the noun phrase's variable, or one
of its own. -/
def everyHasSent (cs : List Chunk) : Option (List Chunk) := do
  let r ← kw [w!"every"] cs
  let (np, r1) ← chunksUntilV [w!"has"] r [] <|> chunksUntilV [w!"contains"] r []
  let _ ← kw [w!"has"] r1 <|> kw [w!"contains"] r1
  if np.isEmpty then none
  -- (a formula after a preposition is a complement, `every countable subset of
  -- $\mathbb{R}$ has …`: the object has a variable of its own)
  -- (`every subgroup of $G$ containing $g$`: a formula after a word that takes an object is
  -- that object, not the variable)
  let objectTaker : Bool := match np.reverse with
    | .m _ :: .w p :: _ => objectWord p
    | _ => false
  -- (`every subgroup of a group $G$ has …`: the letter is that of the group)
  let inner : Bool := ((List.range np.length).find? fun i => (match (np[i]? : Option Chunk) with | some (.m _) => true | _ => false) &&
    !(match (np[i + 1]? : Option Chunk) with | some (.p 45) => true | _ => false)).any (insideArticle np)
  if objectTaker || inner then
    let v : Codes := w!"ve"
    return [.w w!"for", .w w!"every"] ++ withVarAt np v ++ [.p 44, .m [.id v]] ++ r1
  match np.getLast? with
  | some (.m [.id v]) => some ([.w w!"for", .w w!"every"] ++ np ++ [.p 44, .m [.id v]] ++ r1)
  -- (a variable with a bound, `Every integer $n>1$ has …`)
  | some (.m (.id v :: t :: _)) =>
    if (Math.relOf t).isSome then some ([.w w!"for", .w w!"every"] ++ np ++ [.p 44, .m [.id v]] ++ r1)
    else
      let v : Codes := w!"ve"
      some ([.w w!"for", .w w!"every"] ++ np ++ [.m [.id v], .p 44, .m [.id v]] ++ r1)
  | _ =>
    let v : Codes := w!"ve"
    some ([.w w!"for", .w w!"every"] ++ withVarAt np v ++ [.p 44, .m [.id v]] ++ r1)

/-- Whether a chunk says something: a verb, or a formula that is a statement. -/
def saysSomething (c : Chunk) : Bool := match c with
  | .w w => isStatementVerb w
  | .m ts => match readFormula ts with
    | some (.chain ..) | some (.conj _) | some (.lnot _) | some (.quant ..) | some (.land ..) | some (.lor ..) | some (.limp ..) | some (.liff ..) => true
    | _ => false
  | _ => false

/-- Whether `a` joins statements: `$x^2\ge0$, and $x^2>0$`, `$x$ is positive and the number $y$ is negative`, `$x^2\ge0$, with $x^2>0$`. A
condition after them (`A, and B if C`) is one of the last statement alone, and after `A and B`, without the comma, it is not clear of which:
neither is read here (`Natural.consequenceStep`, `Natural.unclearCondition`). With a comma before it, `A and B, if C`, the condition is one of all.
Two subjects or two predicates of one statement (`$x$ and $y$ are positive`, `$f$ is even and bounded`) join none. A display is a formula. -/
def joinsStatements (a : List Chunk) : Bool :=
  let a : List Chunk := a.map fun c => match c with | .d ts _ => .m ts | c => c
  (List.range a.length).any fun j =>
    let comma : Bool := j > 0 && (match (a[j - 1]? : Option Chunk) with | some (Chunk.p 44) => true | _ => false)
    let post : Option (List Chunk) := match (a[j]? : Option Chunk) with
      | some (Chunk.w w) => if w == w!"and" || (comma && [w!"with", w!"but", w!"while", w!"whereas", w!"so"].contains w) then some (a.drop (j + 1)) else none
      | some (Chunk.p 59) => some (a.drop (j + 1))
      | _ => none
    match post with
    | none => false
    | some r => (a.take j).any saysSomething &&
      (ownStatement r || (match r with
        | .m _ :: r' => (r'.find? fun c => match c with | .m _ | .p 44 => false | .w w => w != w!"and" | _ => true).any saysSomething
        | .w w :: r' => [w!"the", w!"it", w!"its", w!"they", w!"their", w!"a", w!"an", w!"one", w!"any", w!"hence", w!"so", w!"thus", w!"therefore",
            w!"moreover", w!"also", w!"in", w!"then", w!"exactly", w!"at"].contains w && r'.any saysSomething
        | _ => false))

/-- Whether `a` ends with statements that stand beside each other, with nothing but a comma between them: `$x^2\ge0$, $x^2>0$`, `we have $a>1$, $b>2$`. A
condition behind them is one of the last statement alone (`Compose.combine`). Not behind a phrase, `for $x>0$, $x+1>1$`. -/
def besideEachOther (a : List Chunk) : Bool :=
  let a : List Chunk := a.map fun c => match c with | .d ts _ => .m ts | c => c
  let a := (a.reverse.takeWhile fun c => match c with | .w w => w != w!"then" | _ => true).reverse
  let a := a.dropWhile fun c => match c with
    | .w w => [w!"we", w!"have", w!"also", w!"moreover", w!"hence", w!"thus", w!"therefore", w!"so", w!"it", w!"holds", w!"that"].contains w
    | .p _ => true
    | _ => false
  (match a with | c@(.m _) :: _ => saysSomething c | _ => false) &&
    (List.range a.length).any fun j => j > 0 && (match (a[j]? : Option Chunk) with | some (Chunk.p 44) => true | _ => false) &&
      (match a.drop (j + 1) with | r@(.m _ :: _) => ownStatement r | _ => false)

/-- Whether a statement of its own stands behind the condition `b` of `$A$ if $B$`, `$n$ is odd, and $n^2$ is odd` (`, but`, `, while`, `, so`): it is no part of the
condition, and the forms that put the condition first do not read the sentence. A list is one condition, `$B_1$, $B_2$, and $B_3$`, and ends with its `and`. -/
def statesBehindIf (b : List Chunk) : Bool :=
  let others := [w!"but", w!"while", w!"whereas", w!"so", w!"hence", w!"thus", w!"therefore", w!"moreover", w!"furthermore"]
  -- (`list`: behind a comma of a list that has not come to its `and`)
  let rec go : Bool → List Chunk → Bool
    | _, [] => false
    | list, c :: rest => match c with
      | .p 59 => true
      | .p 44 => (match rest with
        | .w w :: _ => if [w!"and", w!"or"].contains (lower w) then !list || go list rest else others.contains (lower w) || go true rest
        | _ => go true rest)
      | .w w => go (list && ![w!"and", w!"or"].contains (lower w)) rest
      | _ => go list rest
  go false b

/-- Whether the statement `a` in front of a condition `b` at the end is `$A$, that is, $B$` or `$A$, in particular $B$`, where `$A$` names no letter of the condition: this is one of `$B$` alone,
`$f$ is increasing, that is, $f(x)\le f(y)$ for $x\le y$`, and the forms that put the condition first do not read the sentence. -/
def restatesApart (a b : List Chunk) : Bool :=
  let letters (cs : List Chunk) : List MTok := cs.flatMap fun c => match c with
    | .m ts | .d ts _ => ts.filter fun t => match t with | .id _ => true | .cmd n => isLetterName n | _ => false
    | _ => []
  let named := letters b
  (List.range a.length).any fun k => match a.drop k with
    | .p 44 :: .w v :: .w w :: rest => [(w!"that", w!"is"), (w!"in", w!"particular"), (w!"in", w!"other")].contains (lower v, lower w) && !rest.isEmpty &&
        !(letters (a.take k)).any named.contains
    | _ => false

/-- `[Then] CLAUSE if CLAUSE'.` as `If CLAUSE', then CLAUSE.`: a condition after the claim
(not `if and only if`, `only if`, `even if`; not after joined statements without a comma before it, `joinsStatements`, `besideEachOther`, `restatesApart`). -/
def postIfSent (cs : List Chunk) : Option (List Chunk) := do
  let (cs, stop) : List Chunk × List Chunk := match cs.getLast? with
    | some (.p 46) => (cs.dropLast, [.p 46])
    | _ => (cs, [])
  let body := (kw [w!"then"] cs).getD cs
  let i ← (List.range body.length).find? fun i => match (body[i]? : Option Chunk) with
    | some (Chunk.w w) => w == w!"if" && i > 0 &&
      (match (body[i - 1]? : Option Chunk) with
        | some (Chunk.w p) => p != w!"only" && p != w!"even" && p != w!"and"
        | _ => true) &&
      (match (body[i + 1]? : Option Chunk) with
        | some (Chunk.w a) => a != w!"and"
        | _ => true)
    | _ => false
  let a := (body.take i).reverse.dropWhile (fun c => match c with | .p 44 => true | _ => false) |>.reverse
  let b := body.drop (i + 1)
  if a.isEmpty || b.isEmpty || (a.length == i && (joinsStatements a || besideEachOther a || restatesApart a b)) then none
  -- (one condition: no second `if`)
  if b.any (fun c => match c with | .w w => w == w!"if" | _ => false) then none
  -- (`$A$ if $B$, and $C$`)
  if statesBehindIf b then none
  -- (not a claim that binds variables of its own, which the condition may be about)
  let binding := [w!"there", w!"exists", w!"exist", w!"such", w!"some", w!"every", w!"all", w!"each", w!"any", w!"unique"]
  if a.any (fun c => match c with | .w w => binding.contains w | _ => false) then none
  some ([.w w!"if"] ++ b ++ [.p 44, .w w!"then"] ++ a ++ stop)

/-- `[Then] A only if B.` as `If A, then B.`; `A provided [that] B.` as `If B, then A.`; `A unless
$φ$.` as `If $\neg(φ)$, then A.` -/
def postCondSent (cs : List Chunk) : Option (List Chunk) := do
  let (cs, stop) : List Chunk × List Chunk := match cs.getLast? with
    | some (.p 46) => (cs.dropLast, [.p 46])
    | _ => (cs, [])
  let body := (kw [w!"then"] cs).getD cs
  let isW (w : Codes) (c : Option Chunk) : Bool := match c with | some (.w v) => v == w | _ => false
  let i ← (List.range body.length).find? fun i => i > 0 &&
    ((isW w!"only" body[i]? && isW w!"if" body[i + 1]?) || isW w!"unless" body[i]? || isW w!"provided" body[i]?)
  let a := (body.take i).reverse.dropWhile (fun c => match c with | .p 44 => true | _ => false) |>.reverse
  let (kind, b) : Nat × List Chunk :=
    if isW w!"only" body[i]? then (0, body.drop (i + 2))
    else if isW w!"unless" body[i]? then (1, body.drop (i + 1))
    else (2, (kw [w!"that"] (body.drop (i + 1))).getD (body.drop (i + 1)))
  if a.isEmpty || b.isEmpty || ((kind == 0 || a.length == i) && (joinsStatements a || besideEachOther a || restatesApart a b)) then none
  -- (`A only if B, and C`: `C` is a statement of its own)
  if (kind == 0 && joinsStatements b) || statesBehindIf b then none
  -- (one condition, and no claim that binds variables of its own)
  let binding := [w!"there", w!"exists", w!"exist", w!"such", w!"some", w!"every", w!"all", w!"each", w!"any", w!"unique",
    w!"if", w!"only", w!"unless", w!"provided", w!"iff",
    -- (and no sentence that names: `We say that $x$ is NAME provided …` is a definition)
    w!"say", w!"said", w!"call", w!"called", w!"termed", w!"define", w!"defined", w!"denote", w!"write", w!"let", w!"set"]
  if (a ++ b).any (fun c => match c with | .w w => binding.contains w | _ => false) then none
  match kind with
  | 0 => some ([.w w!"if"] ++ a ++ [.p 44, .w w!"then"] ++ b ++ stop)
  | 1 =>
    match b with
    -- (the condition a formula: its negation)
    | [.m φ] => some ([.w w!"if", .m ([.cmd w!"neg", .sym 40] ++ φ ++ [.sym 41]), .p 44, .w w!"then"] ++ a ++ stop)
    -- (`unless $n$ is odd`: `if $n$ is not odd`; one clause about one subject, without `not`,
    -- `and`, `or` or a comma, whose negation is the `not` after its verb)
    | .m x :: .w v :: rest =>
      if !(v == w!"is" || v == w!"are") || rest.isEmpty then none
      if rest.any (fun c => match c with
          | .w w => [w!"not", w!"and", w!"or", w!"nor", w!"no", w!"never"].contains w
          | .p 44 => true
          | _ => false) then none
      some ([.w w!"if", .m x, .w v, .w w!"not"] ++ rest ++ [.p 44, .w w!"then"] ++ a ++ stop)
    | _ => none
  | _ => some ([.w w!"if"] ++ b ++ [.p 44, .w w!"then"] ++ a ++ stop)

/-- `For all $x$, $φ$.`, `Then for all $x,y$ and $t\in[0,1]$, $φ$.`: letters without a domain
before a formula, as `$φ$ for all $x$` (a real number; a natural number where it is the index
of a subscript). -/
def forAllBare (cs : List Chunk) : Option (List Chunk) := do
  let (lead, cs) : List Chunk × List Chunk := match cs with
    | .w t :: rest => if t == w!"then" then ([.w t], rest) else ([], cs)
    | _ => ([], cs)
  let r ← kw [w!"for", w!"all"] cs <|> kw [w!"for", w!"every"] cs <|> kw [w!"for", w!"any"] cs
  let i ← r.findIdx? fun c => match c with | .p 44 => true | _ => false
  let bs := r.take i
  let rest := r.drop (i + 1)
  -- (the first binder: letters only)
  let .m ts :: more := bs | none
  if !(ts.all fun t => match t with | .id _ | .sym 44 => true | _ => false) then none
  -- (then `and $t\in[0,1]$`, or nothing)
  match more with
  | [] | [.w _, .m _] | [.w _, .w _, .m _] => pure ()
  | _ => none
  -- the clause: one formula
  let [.m f, .p 46] := rest | none
  some (lead ++ [.m f, .w w!"for", .w w!"all"] ++ bs ++ [.p 46])

/-- `[Then] CLAUSE for $φ$.` with a condition `φ` of order relations (`for $0<k<p$`) as
`If $φ$, then CLAUSE.`: for every value of its new variables. -/
def postForSent (cs : List Chunk) : Option (List Chunk) := do
  let (cs, stop) : List Chunk × List Chunk := match cs.getLast? with
    | some (.p 46) => (cs.dropLast, [.p 46])
    | _ => (cs, [])
  let body := (kw [w!"then"] cs).getD cs
  let n := body.length
  if n < 3 then none
  let .w fw := body[n - 2]! | none
  if fw != w!"for" then none
  let .m ts := body[n - 1]! | none
  let c ← readFormula ts
  match c with
  | .chain _ rs =>
    if !(rs.all fun (rel, _) => rel == .lt || rel == .le || rel == .gt || rel == .ge || rel == .ne) then none
  | _ => none
  let a := (body.take (n - 2)).reverse.dropWhile (fun c => match c with | .p 44 => true | _ => false) |>.reverse
  if a.isEmpty || (a.length == n - 2 && (joinsStatements a || restatesApart a [.m ts])) then none
  -- (not a clause that binds variables of its own, which the condition may be about:
  -- `there exists $\delta>0$ such that … for $|x-1|<\delta$`)
  let binding := [w!"there", w!"exists", w!"exist", w!"such", w!"some", w!"every", w!"all", w!"each", w!"any", w!"unique"]
  if a.any (fun c => match c with | .w w => binding.contains w | _ => false) then none
  some ([.w w!"if", .m ts, .p 44, .w w!"then"] ++ a ++ stop)

/-- `Every bounded monotone sequence converges.`, `Every NP diverges`, `… vanishes …`, `…
divides $n$`: as `For every NP $v$, $v$ converges.` (a verb of the third person, without a
variable after the noun phrase: a fresh one). -/
def everyVerbSent (cs : List Chunk) : Option (List Chunk) := do
  let r ← kw [w!"every"] cs
  let verbs : List Codes := [w!"converges", w!"diverges", w!"vanishes", w!"divides", w!"satisfies",
    w!"attains", w!"admits", w!"lies", w!"belongs", w!"equals", w!"exceeds", w!"commutes"]
  let i ← (List.range r.length).find? fun i => match (r[i]? : Option Chunk) with
    | some (Chunk.w w) => verbs.contains w
    | _ => false
  let np := r.take i
  if np.isEmpty then none
  -- (`converges`, `diverges` as the text before reads them after a formula: `is convergent`,
  -- `is converging to $l$`)
  let tail : List Chunk := match r.drop i with
    | .w v :: .w t :: rest => if v == w!"converges" && t == w!"to" then .w w!"is" :: .w w!"converging" :: .w t :: rest else r.drop i
    | .w v :: rest =>
      let atEnd := match rest with | [] | .p _ :: _ => true | _ => false
      if (v == w!"converges" || v == w!"diverges") && atEnd then
        .w w!"is" :: .w (if v == w!"converges" then w!"convergent" else w!"divergent") :: rest
      else r.drop i
    | _ => r.drop i
  -- (`every divisor of $a$ divides $b$`, `every integer greater than $a$ exceeds $b$`: `a` is the object of a word, and the noun phrase has a
  -- variable of its own)
  let words := np.all fun c => match c with
    | .w w => ![w!"that", w!"which", w!"such", w!"whose", w!"where"].contains w
    | .p 45 | .m _ => true
    | _ => false
  if ((npFormula np).map (·.2)).getD false then
    if !words then none
    return [.w w!"for", .w w!"every"] ++ withVarAt np w!"ve" ++ [.p 44, .m [.id w!"ve"]] ++ tail
  -- (a noun phrase of words, and possibly its variable at the end)
  if !(np.dropLast.all fun c => match c with | .w _ | .p 45 => true | _ => false) then none
  match np.getLast? with
  | some (.m [.id v]) => some ([.w w!"for", .w w!"every"] ++ np ++ [.p 44, .m [.id v]] ++ tail)
  | some (.w _) =>
    -- (a letter of its own, which no later sentence can name)
    some ([.w w!"for", .w w!"every"] ++ np ++ [.m [.id w!"ve"], .p 44, .m [.id w!"ve"]] ++ tail)
  | _ => none

/-- `[Consequently,] [the functions] $\rho$, $\nu$, and $\eta$ are affine on $\mathcal C$.` as
`$\rho$ is affine on $\mathcal C$ and $\nu$ is … and $\eta$ is ….`: what is said of several
symbols is said of each. -/
def pluralSubjSent (cs : List Chunk) : Option (List Chunk) := do
  let (_, cs) := marker cs
  let cs := (kw [w!"the", w!"functions"] cs <|> kw [w!"the", w!"maps"] cs <|> kw [w!"the", w!"coefficients"] cs <|>
    kw [w!"the", w!"quantities"] cs).getD cs
  -- the symbols, separated by `,`, `and` and `, and`
  let rec subjects : Nat → List Chunk → List (List MTok) → Option (List (List MTok) × List Chunk)
    | 0, _, _ => none
    | f + 1, cs, acc =>
      match cs with
      | Chunk.m ts :: r =>
        let single := match readFormula ts with | some (.id _) => true | _ => false
        if !single then none else
        let acc := ts :: acc
        match r with
        | Chunk.p 44 :: Chunk.w a :: r' => if a == w!"and" then subjects f r' acc else none
        | Chunk.p 44 :: r' => subjects f r' acc
        | Chunk.w a :: r' =>
          if a == w!"and" then subjects f r' acc
          else if a == w!"are" then some (acc.reverse, r') else none
        | _ => none
      | _ => none
  let (subs, rest) ← subjects (cs.length + 1) cs []
  if subs.length < 2 then none
  let (body, stop) : List Chunk × List Chunk := match rest.getLast? with
    | some (Chunk.p 46) => (rest.dropLast, [Chunk.p 46])
    | _ => (rest, [])
  -- (`$a$ and $b$ are less than $k$ for some integer $k$`: one `k` for both of them)
  if (List.range body.length).any fun i => saysThereIs (body.drop i) then none
  -- (one statement: no further clause, and no plural predicate about them together)
  if body.isEmpty || body.any (fun (c : Chunk) => match c with
      | Chunk.p _ => true
      | Chunk.w w => [w!"and", w!"or", w!"equal", w!"distinct", w!"disjoint", w!"independent", w!"the", w!"each",
          w!"mutually", w!"pairwise", w!"inverse", w!"inverses", w!"transposes",
          -- (nor a link: `$a$ and $b$ are positive if and only if $c>1$` is one equivalence)
          w!"if", w!"iff", w!"only", w!"implies", w!"when", w!"whenever", w!"unless", w!"provided", w!"exactly", w!"precisely"].contains w
      | _ => false) then none
  let parts := subs.map fun ts => [Chunk.m ts, Chunk.w w!"is"] ++ body
  some ((parts.intersperse [Chunk.w w!"and"]).flatten ++ stop)

/-- `… is ADJ, ADJ and ADJ.` as `… is ADJ and ADJ and ADJ.`: a list of adjectives with
commas, to the end of the sentence (words only, none of which starts another clause). -/
def adjCommaSent (cs : List Chunk) : Option (List Chunk) := do
  let isIs (c : Chunk) : Bool := match c with | Chunk.w w => w == w!"is" | _ => false
  let i ← (List.range cs.length).reverse.find? fun i => match cs[i]? with | some c => isIs c | none => false
  let rest := cs.drop (i + 1)
  let (body, stop) : List Chunk × List Chunk := match rest.getLast? with
    | some (Chunk.p 46) => (rest.dropLast, [Chunk.p 46])
    | _ => (rest, [])
  let isComma (c : Chunk) : Bool := match c with | Chunk.p 44 => true | _ => false
  let isW (c : Chunk) : Bool := match c with | Chunk.w _ => true | _ => false
  -- (a formula only before a hyphen, `$2$-regular`)
  let isHy (c : Chunk) : Bool := match c with | Chunk.p 45 => true | _ => false
  let okPairs := (body.zip (body.drop 1 ++ [Chunk.p 46])).all fun (c, next) =>
    isW c || isComma c || isHy c || (match c with | Chunk.m _ => isHy next | _ => false)
  if body.isEmpty || !okPairs || !body.any isComma then none
  let ws : List Codes := body.filterMap fun (c : Chunk) => match c with | Chunk.w w => some w | _ => none
  let stopWords := [w!"hence", w!"so", w!"where", w!"which", w!"since", w!"because", w!"as", w!"then", w!"but",
    w!"if", w!"while", w!"for", w!"with", w!"that", w!"a", w!"an", w!"the", w!"is", w!"are", w!"has", w!"we",
    w!"it", w!"there", w!"by", w!"or", w!"not"]
  if !ws.contains w!"and" || ws.any (fun w => stopWords.contains w) then none
  -- (each part has a word)
  if (match body.head? with | some c => isComma c | none => true) ||
      (match body.getLast? with | some c => isComma c | none => true) ||
      (body.zip (body.drop 1)).any (fun (a, b) => isComma a && isComma b) then none
  let ands : List Chunk := (body.zip (body.drop 1 ++ [Chunk.p 46])).filterMap fun (c, next) =>
    if isComma c then (match next with
      | Chunk.w w => if w == w!"and" then none else some (Chunk.w w!"and")
      | _ => none)
    else some c
  some (cs.take (i + 1) ++ ands ++ stop)

/-- `Let $M$ be the NOTION …`, `let $\varphi$ denote [the] NOTION`: for a sentence with no
other reading, the variable is the value of a notion of the vocabulary (`letBinder`). -/
def letTheSent (cs : List Chunk) : Option (List Chunk) :=
  -- `Let $\varphi$ denote Euler's totient function.`: a name without arguments, for the
  -- article (as `We write $\varphi$ for Euler's totient function.`)
  let named : Option (List Chunk) := match cs with
    | Chunk.w a :: Chunk.m v :: Chunk.w b :: rest =>
      if a == w!"let" && b == w!"denote" && !rest.isEmpty &&
          rest.all (fun c => match c with | Chunk.w _ | Chunk.p 46 | Chunk.p 45 => true | _ => false) then
        some ([Chunk.w w!"we", .w w!"write", .m v, .w w!"for"] ++ rest)
      else none
    | _ => none
  if named.isSome then named else
  let rec go : Nat → List Chunk → Bool → List Chunk → Option (List Chunk)
    | 0, _, _, _ => none
    | _ + 1, [], hit, acc => if hit then some acc.reverse else none
    | f + 1, Chunk.w a :: Chunk.m v :: Chunk.w b :: rest, hit, acc =>
      if a == w!"let" && (b == w!"be" || b == w!"denote") then
        match rest with
        | Chunk.w t :: rest' =>
          if t == w!"the" then go f rest' true ([Chunk.w w!"@the", .w w!"be", .m v, .w a] ++ acc)
          else if b == w!"denote" then go f rest true ([Chunk.w w!"@the", .w w!"be", .m v, .w a] ++ acc)
          else go f (Chunk.m v :: Chunk.w b :: rest) hit (Chunk.w a :: acc)
        | _ => go f (Chunk.m v :: Chunk.w b :: rest) hit (Chunk.w a :: acc)
      else go f (Chunk.m v :: Chunk.w b :: rest) hit (Chunk.w a :: acc)
    | f + 1, c :: rest, hit, acc => go f rest hit (c :: acc)
  go (cs.length + 1) cs false []

/-- A sentence: an assumption, a contradiction, or one of the other forms, possibly
ending in a contradiction. -/
def sentence0 (cs : List Chunk) : Option Sent :=
  match supposeSent cs <|> contradictionSent cs <|> organizeSent cs with
  | some s => some s
  | none =>
    match stripContradiction cs with
    | some cs' =>
      match sentenceCore cs' with
      | some (.claims topic binds cls) => some (.claimsContra topic binds cls)
      | _ => none
    | none => sentenceCore cs

/-- The condition of a notion as a statement: whatever is read as a claim (`for all
$x,y\in X$ there is an isometry $f\colon X\to X$ with $f(x)=y$`), its binders around its
clauses. -/
def claimCond (r : List Chunk) : Option NotionCond := do
  let r := optPunct 44 r
  let .claims _ binds cls ← sentenceCore r | none
  if cls.isEmpty || cls.any (fun c => !c.defs.isEmpty || !c.forDefs.isEmpty || !c.cites.isEmpty) then none
  let each := cls.map fun c => c.binds.foldr (fun b acc => Clause.under b acc) c.clause
  let body := match each with | [c] => c | cs => Clause.both cs
  some (.clause (binds.foldr (fun b acc => Clause.under b acc) body))

/-- A notion whose condition is a statement that is read as a claim, where the forms of
`notionCond` do not read it. -/
def notionDefWide (cs : List Chunk) : Option Sent :=
  let (_, cs) := marker cs
  match notionDefWith (fun r => notionCond r <|> claimCond r) cs with
  | some (.defNotion np name abbr cond noun) => some (.defNotion np name abbr cond noun)
  | some (.defRelNotion np name prep obj cond noun more) => some (.defRelNotion np name prep obj cond noun more)
  | some (.defVerb np ws base obj cond) => some (.defVerb np ws base obj cond)
  | _ => none

/-! ## The forms of a definition in words

An article names a notion in many ways: `A NP $x$ is called NAME if COND.`, `We say that
$x$ is NAME when COND.`, `If COND, then $x$ is said to be NAME.`, `A NP $x$ such that COND
is called a NAME.`, `A NAME is a NP $x$ such that COND.`, `A NP is NAME provided COND.`
(the subject without a variable: `it` in the condition). Each of them has a subject, a
name and a condition: the parts of a `DefForm`, which is read as `SUBJECT is called NAME if
COND.` A form without a verb that names (`is called`, `we say`, `is said to be`: `A NP $x$
is NAME if COND`, `A NAME is a NP …`) is a definition only in a definition. -/

/-- A definition of a notion in words, in the parts that every form of it has. -/
structure DefForm where
  /-- The subject: `[a] NOUN $x$` or `$x$`; of a subject without a variable (`a metric
  space`), the noun phrase with a variable of its own. -/
  subj : List Chunk
  /-- The name, as the sentence writes it: words and hyphens, `(ABBR)`. -/
  name : List Chunk
  /-- `is called a NAME`: the name of a kind of object. -/
  noun : Bool
  /-- The condition, with the full stop; empty when the sentence gives none. -/
  cond : List Chunk
  deriving Repr, Inhabited

namespace DefForm

/-- `SUBJECT is called [a] NAME if COND.` -/
def canon (f : DefForm) : List Chunk :=
  f.subj ++ [.w w!"is", .w w!"called"] ++ (if f.noun then [.w w!"a"] else []) ++ f.name ++ [.w w!"if"] ++ f.cond

/-- The verbs that name. -/
def verbs : List (List Codes) :=
  [[w!"is", w!"said", w!"to", w!"be"], [w!"are", w!"said", w!"to", w!"be"], [w!"will", w!"be", w!"said", w!"to", w!"be"],
   [w!"is", w!"called"], [w!"are", w!"called"], [w!"will", w!"be", w!"called"], [w!"shall", w!"be", w!"called"],
   [w!"is", w!"also", w!"called"], [w!"is", w!"then", w!"called"], [w!"is", w!"often", w!"called"],
   [w!"is", w!"usually", w!"called"], [w!"is", w!"simply", w!"called"], [w!"is", w!"termed"], [w!"are", w!"termed"],
   [w!"is", w!"known", w!"as"], [w!"are", w!"known", w!"as"], [w!"is", w!"referred", w!"to", w!"as"],
   [w!"is", w!"defined", w!"to", w!"be"], [w!"is", w!"then", w!"said", w!"to", w!"be"]]

/-- The words between the name and the condition. -/
def conns : List (List Codes) :=
  [[w!"if", w!"and", w!"only", w!"if"], [w!"if"], [w!"iff"], [w!"when"], [w!"whenever"], [w!"provided", w!"that"],
   [w!"provided"], [w!"in", w!"case"], [w!"precisely", w!"when"], [w!"exactly", w!"when"], [w!"precisely", w!"if"],
   [w!"exactly", w!"if"], [w!"as", w!"soon", w!"as"]]

/-- The words that begin the condition of a relative clause. -/
def rels : List (List Codes) :=
  [[w!"such", w!"that"], [w!"satisfying"], [w!"with"], [w!"for", w!"which"], [w!"so", w!"that"], [w!"having"],
   [w!"which", w!"satisfies"], [w!"that", w!"satisfies"], [w!"where"]]

/-- The first place of `cs` where one of the phrases begins (the earliest phrase of the list
there), and what follows the phrase. -/
def firstAt (pats : List (List Codes)) (cs : List Chunk) : Option (Nat × List Chunk) :=
  (List.range cs.length).findSome? fun i => pats.findSome? fun p => (kw p (cs.drop i)).map (i, ·)

/-- `[a|an] NAME [(ABBR)]`, and nothing else: is the name of a kind of object, and the name. -/
def nameOf (cs : List Chunk) : Option (Bool × List Chunk) :=
  let (noun, r) := match kw [w!"a"] cs <|> kw [w!"an"] cs with
    | some r => (true, r)
    | none => (false, cs)
  match nameAbbr r with
  | some (_, _, []) => some (noun, r)
  | _ => none

/-- Words that only lead to the definition. -/
def leads : List (List Codes) :=
  [[w!"recall", w!"that"], [w!"here"], [w!"further"], [w!"now"], [w!"more", w!"generally"], [w!"in", w!"this", w!"case"],
   [w!"as", w!"usual"], [w!"and"], [w!"in", w!"general"], [w!"accordingly"], [w!"henceforth"]]

def stripLead : Nat → List Chunk → List Chunk
  | 0, cs => cs
  | f + 1, cs =>
    match cs with
    | .w v :: .r .cite _ :: r => if v == w!"following" then stripLead f (optPunct 44 r) else cs
    | _ =>
      match leads.findSome? (kw · cs) with
      | some r => stripLead f (optPunct 44 r)
      | none => cs

/-- Without the citations of the sentence: `(cf. \cite{a})`, `, see \cite{a}`, `\cite{a}`. -/
def dropCites : Nat → List Chunk → List Chunk
  | 0, cs => cs
  | _, [] => []
  | f + 1, c :: cs =>
    let isCite (y : Chunk) : Bool := match y with | .r .cite _ => true | _ => false
    match c with
    | .p 40 =>
      let inner := cs.takeWhile fun y => match y with | .p 41 => false | _ => true
      if inner.length < cs.length && inner.length ≤ 8 && inner.any isCite then dropCites f (cs.drop (inner.length + 1))
      else c :: dropCites f cs
    | .p 44 =>
      match cs with
      | .w v :: y :: r => if (v == w!"see" || v == w!"cf") && isCite y then dropCites f r else c :: dropCites f cs
      | _ => c :: dropCites f cs
    | .w v =>
      match cs with
      | y :: r => if (v == w!"see" || v == w!"cf") && isCite y then dropCites f r else c :: dropCites f cs
      | _ => c :: dropCites f cs
    | _ => if isCite c then dropCites f cs else c :: dropCites f cs

/-- The singular of a plural by rule: `classes`, `families`, `maps`. -/
def singular (w : Codes) : Option Codes :=
  if let some s := [(w!"vertices", w!"vertex"), (w!"matrices", w!"matrix"), (w!"indices", w!"index")].lookup w then some s else
  match w.reverse with
  | 115 :: 101 :: 105 :: r => some ((121 :: r).reverse)
  | 115 :: 101 :: 115 :: 115 :: r => some ((115 :: 115 :: r).reverse)
  | 115 :: 101 :: 120 :: r => some ((120 :: r).reverse)
  | 115 :: 101 :: 104 :: r => some ((104 :: r).reverse)
  | 115 :: 115 :: _ => none
  | 115 :: r => if r.length < 3 then none else some r.reverse
  | _ => none

/-- A sentence without the adverbs inside its verb: `is then called`, `will also be said to
be`. -/
def dropAdverbs : List Chunk → List Chunk
  | .w a :: .w b :: .w c :: r =>
    if [w!"is", w!"are", w!"be", w!"will", w!"shall"].contains a &&
        [w!"then", w!"also", w!"often", w!"usually", w!"simply", w!"sometimes", w!"commonly", w!"henceforth", w!"thus", w!"now"].contains b &&
        [w!"called", w!"said", w!"termed", w!"be", w!"known", w!"referred"].contains c
    then .w a :: dropAdverbs (.w c :: r) else .w a :: dropAdverbs (.w b :: .w c :: r)
  | c :: r => c :: dropAdverbs r
  | [] => []

/-- A letter that the sentence does not use. -/
def freshVar (cs : List Chunk) : Codes :=
  let used : List Codes := cs.flatMap fun c => match c with
    | .m ts | .d ts _ => ts.filterMap fun t => match t with | .id v => some v | _ => none
    | _ => []
  ([w!"X", w!"Y", w!"Z", w!"W", w!"V", w!"U", w!"T", w!"S", w!"Q", w!"P"].find? (!used.contains ·)).getD w!"X"

/-- The words at which the noun phrase after `its` ends. -/
def itsStops : List Codes :=
  [w!"is", w!"are", w!"has", w!"have", w!"acts", w!"act", w!"satisfies", w!"satisfy", w!"coincides", w!"equals",
   w!"contains", w!"exists", w!"converges", w!"vanishes", w!"lies", w!"belongs", w!"admits", w!"does", w!"can",
   w!"and", w!"or", w!"if", w!"of", w!"in", w!"on", w!"with", w!"for", w!"to", w!"its", w!"it"]

/-- `it` as the variable of the subject, `its WORDS` as `the WORDS of` it. -/
def resolveIt (v : Codes) : Nat → List Chunk → List Chunk
  | 0, cs => cs
  | _, [] => []
  | f + 1, .w w :: cs =>
    if w == w!"it" then .m [.id v] :: resolveIt v f cs
    else if w == w!"its" then
      let ws := cs.takeWhile fun c => match c with
        | .w u => !itsStops.contains u
        | .p 45 => true
        | _ => false
      if ws.isEmpty then .w w :: resolveIt v f cs
      else [.w w!"the"] ++ ws ++ [.w w!"of", .m [.id v]] ++ resolveIt v f (cs.drop ws.length)
    else .w w :: resolveIt v f cs
  | f + 1, c :: cs => c :: resolveIt v f cs

/-- The subject of a definition, where `cs` is nothing else: `[a|an] NOUN $x$`, `$x$`; or
`[a|an|the|such a|this|any|every] NOUN`, without a variable (then: the variable it is given). -/
def subjectOf (fresh : Codes) (cs : List Chunk) : Option (List Chunk × Option Codes) :=
  let art := (kw [w!"a"] cs <|> kw [w!"an"] cs).getD cs
  match nounVar art with
  | some (np, []) => some (np, none)
  | _ =>
    let r := ([[w!"such", w!"a"], [w!"such", w!"an"], [w!"a"], [w!"an"], [w!"the"], [w!"this"], [w!"any"], [w!"every"]].findSome?
      (kw · cs)).getD cs
    let words := r.all fun c => match c with
      | .w v => !notionStops.contains v
      | .p 45 => true
      | _ => false
    if r.isEmpty || !words || r.length > 5 then none else some (r ++ [.m [.id fresh]], some fresh)

/-- The forms of the sentence as a definition, the likeliest first. `inDef`: the sentence is
in a definition, where `A NP $x$ is NAME if COND` and `A NAME is a NP $x$ such that COND`
define too. -/
def forms (inDef : Bool) (cs0 : List Chunk) : List DefForm :=
  let (_, cs) := marker cs0
  let cs := dropAdverbs (dropCites (cs.length + 1) (stripLead 4 cs))
  let fresh := freshVar cs
  let noStop (r : List Chunk) : List Chunk := match r.getLast? with
    | some (.p 46) => r.dropLast
    | _ => r
  let withIt (v : Option Codes) (cond : List Chunk) : List Chunk := match v with
    | some v => resolveIt v (cond.length + 1) cond
    | none => cond
  -- `We call SUBJECT NAME if COND.`
  let weCall : Option DefForm := do
    let r ← [[w!"we", w!"call"], [w!"we", w!"will", w!"call"], [w!"we", w!"shall", w!"call"], [w!"let", w!"us", w!"call"]].findSome? (kw · cs)
    let (np, r1) ← nounVar ((kw [w!"a"] r <|> kw [w!"an"] r).getD r)
    let (j, r2) ← firstAt conns r1
    let (noun, name) ← nameOf (r1.take j)
    some { subj := np, name, noun, cond := r2 }
  -- the sentence after `We say that`
  let said : Option (List Chunk) := [[w!"we", w!"say", w!"that"], [w!"we", w!"say"], [w!"we", w!"will", w!"say", w!"that"],
    [w!"we", w!"shall", w!"say", w!"that"], [w!"one", w!"says", w!"that"]].findSome? (kw · cs)
  let body := said.getD cs
  -- `BEFORE is called NAME …`, with the verb that names; or, after `We say that` and in a
  -- definition, `BEFORE is NAME …`
  let atVerb (pats : List (List Codes)) : List DefForm :=
    match firstAt pats body with
    | none => []
    | some (i, after) =>
      let before := body.take i
      -- `SUBJECT is called NAME if COND.`; without a condition last (the name alone)
      let plain : List DefForm := match subjectOf fresh before with
        | none => []
        | some (np, v) =>
          (match firstAt conns after with
            | some (j, r2) => (match nameOf (after.take j) with
              | some (noun, name) => [{ subj := np, name, noun, cond := withIt v r2 }]
              | none => [])
            | none => []) ++
          (match nameOf (noStop after) with
            | some (noun, name) => [{ subj := np, name, noun, cond := [] }]
            | none => [])
      -- `A NP $x$ such that COND is called [a] NAME.`
      let relative : List DefForm := (do
        let (np, r) ← nounVar ((kw [w!"a"] before <|> kw [w!"an"] before).getD before)
        let r1 ← rels.findSome? (kw · (optPunct 44 r))
        if r1.isEmpty then none
        let (noun, name) ← nameOf (noStop after)
        some ({ subj := np, name, noun, cond := r1 ++ [Chunk.p 46] } : DefForm)).toList
      plain.take 1 ++ relative ++ plain.drop 1
  -- `If COND, [then] [we say that] SUBJECT is called NAME.` (`is NAME`, after `we say that`
  -- and in a definition)
  let condFirst : List DefForm := (do
    let r ← [[w!"if"], [w!"when"], [w!"whenever"]].findSome? (kw · cs)
    -- (the clause that names, after the last comma that leaves one)
    (List.range r.length).reverse.findSome? fun k =>
      match (r[k]? : Option Chunk) with
      | some (Chunk.p 44) =>
        if k == 0 then none else
        let s := r.drop (k + 1)
        let s := (kw [w!"then"] s).getD s
        let (s, weSay) := match [[w!"we", w!"say", w!"that"], [w!"we", w!"say"]].findSome? (kw · s) with
          | some s' => (s', true)
          | none => (s, false)
        match firstAt verbs s <|> (if weSay || inDef then firstAt [[w!"is"]] s else none) with
        | none => none
        | some (i, after) =>
          match subjectOf fresh (s.take i), nameOf (noStop after) with
          | some (np, v), some (noun, name) =>
            let cond := r.take k
            -- (`If a group $G$ is abelian, then $G$ is called NAME`: the subject is the noun
            -- phrase of the condition)
            let (np, cond) : List Chunk × List Chunk := match np with
              | [Chunk.m [.id x]] =>
                ((List.range cond.length).findSome? fun i =>
                  match kw [w!"a"] (cond.drop i) <|> kw [w!"an"] (cond.drop i) with
                  | some r1 => match nounVar r1 with
                    | some (np', r2) =>
                      if np'.length ≥ 2 && (np'.getLast?.any fun c => match c with | Chunk.m [.id y] => y == x | _ => false)
                      then some (np', cond.take i ++ [Chunk.m [.id x]] ++ r2) else none
                    | none => none
                  | none => none).getD (np, cond)
              | _ => (np, cond)
            some ({ subj := np, name, noun, cond := withIt v (cond ++ [Chunk.p 46]) } : DefForm)
          | _, _ => none
      | _ => none).toList
  let named := atVerb verbs
  let byIs := if said.isSome || inDef then atVerb [[w!"is"]] else []
  -- `A NAME is a NP $x$ such that COND.` (`By a NAME we mean a NP …`, `We define a NAME to be
  -- a NP …`)
  let nounDef : Option DefForm := do
    let (r, sure) ← ((kw [w!"by"] cs).map (·, true)) <|> ((kw [w!"we", w!"define"] cs).map (·, true)) <|> some (cs, false)
    if !(sure || inDef) then none
    let r ← kw [w!"a"] r <|> kw [w!"an"] r
    let (i, after) ← firstAt (if sure then [[w!"we", w!"mean", w!"a"], [w!"we", w!"mean", w!"an"], [w!"to", w!"be", w!"a"],
      [w!"to", w!"be", w!"an"], [w!"as", w!"a"], [w!"as", w!"an"]] else [[w!"is", w!"a"], [w!"is", w!"an"]]) r
    let (_, name) ← nameOf (r.take i)
    let (np, r1) ← nounVar after
    let r2 ← rels.findSome? (kw · (optPunct 44 r1))
    some { subj := np, name, noun := true, cond := r2 }
  weCall.toList ++ condFirst ++ named ++ byIs ++ nounDef.toList

/-- What a sentence that names a notion says of it, where its condition (or its subject) is
not read: the words of the kind of object that it is about (`geodesic space`; none, when
the subject is a formula alone), whether they follow an article (`A NP`, `the NP`; or are a plural),
the name, and whether the name is of a kind of object (`is called a NAME`). -/
structure Shape where
  genus : List Codes
  indefinite : Bool
  name : List Codes
  noun : Bool
  deriving Repr, Inhabited

/-- Words that are not part of a name. -/
def nameStops : List Codes :=
  notionStops ++ [w!"provided", w!"iff", w!"precisely", w!"exactly", w!"denoted", w!"written", w!"which", w!"that",
    w!"where", w!"see", w!"cf", w!"respectively", w!"resp", w!"over", w!"between", w!"under", w!"it", w!"its", w!"this",
    w!"these", w!"such", w!"we", w!"also", w!"simply", w!"called", w!"said", w!"has", w!"have", w!"be", w!"following",
    w!"whose", w!"their", w!"his", w!"her", w!"our", w!"those", w!"both", w!"will", w!"shall", w!"then", w!"only"]

/-- The shapes of the sentence as one that names a notion (`… SUBJECT is called [a] NAME …`,
`we call SUBJECT [a] NAME`), read more freely than `forms`: the subject after the last comma
before the verb, `[a|an|the|any|every|such a] WORDS [$x$] [of …]`; the name, up to the
first word that is not of a name. -/
def shapes (cs0 : List Chunk) : List Shape :=
  let (_, cs) := marker cs0
  let cs := dropAdverbs (dropCites (cs.length + 1) (stripLead 4 cs))
  let dets : List (List Codes × Bool) :=
    [([w!"such", w!"a"], true), ([w!"such", w!"an"], true), ([w!"a"], true), ([w!"an"], true), ([w!"any"], true),
     ([w!"every"], true), ([w!"each"], true), ([w!"the"], true), ([w!"this"], true)]
  -- the words of the kind of object at the start of a subject, and whether they introduce one
  let genusOf (s : List Chunk) : Option (List Codes × Bool × List Chunk) :=
    let (s, indef) := match dets.findSome? (fun (d, i) => (kw d s).map (·, i)) with
      | some r => r
      | none => (s, false)
    let ws := s.takeWhile fun c => match c with
      | .w v => !nameStops.contains v
      | .p 45 => true
      | _ => false
    let words := ws.map fun c => match c with | .w v => v | _ => w!"-"
    if (words.filter (· != w!"-")).length > 4 || words.head? == some w!"-" || words.getLast? == some w!"-" then none
    else some (words, indef, s.drop ws.length)
  -- the name at the start of `r`
  let nameAt (r : List Chunk) : Option (Bool × List Codes) :=
    let (noun, r) := match kw [w!"a"] r <|> kw [w!"an"] r with
      | some r' => (true, r')
      | none => (false, r)
    let ws := r.takeWhile fun c => match c with
      | .w v => !nameStops.contains v
      | .p 45 => true
      | _ => false
    let name := ws.map fun c => match c with | .w v => v | _ => w!"-"
    let n := (name.filter (· != w!"-")).length
    if n == 0 || n > 5 || name.head? == some w!"-" || name.getLast? == some w!"-" then none else
    -- (a formula right after the words belongs to the name: `$n$-th syzygy`, not read)
    match r.drop ws.length with
    | .m _ :: _ => none
    | .p 45 :: _ => none
    | _ => some (noun, name)
  let afterLast (before : List Chunk) : List Chunk :=
    let k := (List.range before.length).reverse.find? fun i => match (before[i]? : Option Chunk) with
      | some (Chunk.p 44) | some (Chunk.p 59) | some (Chunk.p 58) => true
      | some (Chunk.w v) => v == w!"then" || v == w!"that" || v == w!"and"
      | _ => false
    match k with
    | some i => before.drop (i + 1)
    | none => before
  -- (each verb that names: `…, and $B$ is said to be NAME' if …`)
  let byVerb : List Shape := (List.range cs.length).filterMap fun i => do
    let after ← verbs.findSome? fun p => kw p (cs.drop i)
    let subj := afterLast (cs.take i)
    let (genus, indef, rest) ← genusOf subj
    -- (`Finite-dimensional algebras $A$ with … are called …`: the objects of the plural)
    let plural := (kw [w!"are"] (cs.drop i)).isSome
    let (genus, indef) : List Codes × Bool :=
      if !plural then (genus, indef) else
      match genus.getLast? with
      | some w => (match singular w with
          | some w' => (genus.dropLast ++ [w'], true)
          | none => (genus, indef))
      | none => (genus, indef)
    -- (after the words: the variable, and what is said of it; no second formula alone)
    let okRest := match rest with
      | [] => !genus.isEmpty
      | [.m _] => true
      | .m _ :: .w v :: _ => [w!"of", w!"in", w!"on", w!"over", w!"with", w!"such", w!"satisfying", w!"from", w!"for",
          w!"at", w!"whose", w!"which", w!"that"].contains v
      | .w v :: _ => !genus.isEmpty && [w!"of", w!"in", w!"on", w!"over", w!"with", w!"such", w!"satisfying", w!"whose"].contains v
      | _ => false
    if !okRest then none
    let (noun, name) ← nameAt after
    -- (`These maps are called pullbacks`: the name of a kind of object, in the plural)
    let (noun, name) : Bool × List Codes :=
      if !plural || noun then (noun, name) else
      match name.getLast? >>= singular with
      | some w' => if (name.getLast?.any fun w => w.reverse.take 3 == [115, 117, 111] || w.reverse.take 2 == [115, 117]) then (noun, name)
          else (true, name.dropLast ++ [w'])
      | none => (noun, name)
    some ({ genus, indefinite := indef, name, noun } : Shape)
  let byCall : List Shape := (do
    let r ← [[w!"we", w!"call"], [w!"we", w!"will", w!"call"], [w!"we", w!"shall", w!"call"]].findSome? (kw · cs)
    let (genus, indef, rest) ← genusOf r
    match rest with
    | .m _ :: r1 =>
      let (noun, name) ← nameAt r1
      some ({ genus, indefinite := indef, name, noun } : Shape)
    | _ => none).toList
  byVerb ++ byCall

end DefForm

/-- A notion of two objects with a statement as its condition (`… is called a NAME of a NP
$y$ if $x$ divides $y$`), as the sentence stands: its object would be lost in the forms of a
definition, which keep the words of a name. -/
def relNotionDef (cs : List Chunk) : Option Sent :=
  match notionDefWide cs with
  | some (.defRelNotion np name prep obj cond noun more) => some (.defRelNotion np name prep obj cond noun more)
  | some (.defVerb np ws base obj cond) => some (.defVerb np ws base obj cond)
  | _ => none

/-- In a definition, `[A NP] $x$ VERBs [a NP] $y$ if COND.`: a verb that the article defines
(`A real number $x$ dominates a real number $y$ if $x\ge y+1$.`). -/
def verbDefPlain (cs : List Chunk) : Option Sent :=
  let (_, cs) := marker cs
  verbDefWith (fun r => notionCond r <|> claimCond r) true cs

/-- The words with which a sentence says that it names something. -/
def namingWords : List Codes :=
  [w!"called", w!"call", w!"calls", w!"say", w!"says", w!"said", w!"termed", w!"known", w!"referred", w!"define", w!"defined",
   w!"defines", w!"denote", w!"denoted", w!"named", w!"mean"]

/-- `An integer $n$ is even if $4$ divides $n$.` names nothing in a theorem or a proof: it is a
claim there. Such a sentence defines a notion in the running text, in a definition and in an
environment for notation, and elsewhere only with a word that says so (`is called`, `we say
that`). -/
def namesNothing (kind : EnvKind) (cs : List Chunk) (r : Sent) : Bool :=
  let claims : Bool := match kind with
    | .text => false
    | .proof => true
    | .result e => ![w!"def", w!"notation", w!"convention", w!"terminology"].any fun w => e.take w.length == w
  match r with
  | .defNotion .. | .defRelNotion .. | .defVerb .. =>
    claims && !(cs.any fun c => match c with | .w w => namingWords.contains (lower w) | _ => false)
  | _ => false

/-- A sentence that one of the forms of a definition reads, with its condition: the reading
of a sentence that is otherwise not read, or whose reading does not compile. -/
def defAlt (s : Sentence) : Option Sent := do
  if s.ctx.kind == .proof then none
  let cs ← chunks (s.toks.length + 1) s.toks []
  let inDef := match s.ctx.kind with | .result e => e.take 3 == w!"def" | _ => false
  let r ← relNotionDef cs <|> (if inDef then verbDefPlain cs else none) <|>
    (DefForm.forms inDef cs).findSome? fun f => if f.cond.isEmpty then none else notionDefWide f.canon
  if namesNothing s.ctx.kind cs r then none else some r

/-- A sentence that one of the forms of a definition reads, with its condition. -/
def defSentence (inDef : Bool) (cs : List Chunk) : Option Sent :=
  relNotionDef cs <|> (if inDef then verbDefPlain cs else none) <|>
  (DefForm.forms inDef cs).findSome? fun f => if f.cond.isEmpty then none else notionDefWide f.canon

/-- `Let $x$, $y$ and $z$ be as in Theorem~\ref{t}.`, `Let $x,y$ be as in \cref{t}.` -/
def asInSent (cs : List Chunk) : Option Sent := do
  let r ← kw [w!"let"] cs
  -- the letters: `$x$, $y$, and $z$`, `$x,y,z$`
  let letters (ts : List MTok) : Option (List Codes) :=
    ((Math.commaParts (ts.length + 1) 0 [] ts []).filter (!·.isEmpty)).mapM fun p =>
      match readFormula p with
      | some (.id v) => some v
      | _ => none
  let rec vars : Nat → List Chunk → List Codes → Option (List Codes × List Chunk)
    | 0, _, _ => none
    | f + 1, cs, acc => do
      let (ts, r1) ← mathChunk cs
      let vs ← letters ts
      let acc := acc ++ vs
      match r1 with
      | .p 44 :: .w a :: rest@(.m _ :: _) => if a == w!"and" then vars f rest acc else none
      | .p 44 :: rest@(.m _ :: _) => vars f rest acc
      | .w a :: rest@(.m _ :: _) => if a == w!"and" then vars f rest acc else none
      | _ => some (acc, r1)
  let (vs, r1) ← vars (r.length + 1) r []
  let r2 ← kw [w!"be", w!"as", w!"in"] r1
  let (l, r3) ← cite r2 <|> (match r2 with
    | .r .ref l :: rest => some (l, rest)
    | _ => none)
  if vs.isEmpty || !isEnd r3 then none
  some (.asIn vs l)

/-- `[In particular,] the NOUN $x$ is …`, `the WORDS $x$ has …`: the clause about `x`, with what
`the NOUN` says of it (`x` is a NOUN) as a part of what is stated. -/
def theNounSubjSent (cs : List Chunk) : Option Sent := do
  let (topic, cs) := marker cs
  let (said, r) ← nounSubject cs
  let (c, e2) ← andClauses r
  if !isEnd e2 then none
  some (.claims topic [] [{ cites := [], clause := withNouns said c }])

/-- `No NP VP.` as `There is no NP $x$ such that $x$ VP.` (`No integer $n$ satisfies $n^2=2$.`,
`No perfect square is negative.`, `No prime greater than $2$ is even.`): the noun phrase's
variable, or one of its own (not `no two …`, `no other …`, `no more than …`). -/
def noSent (cs : List Chunk) : Option (List Chunk) := do
  if subjectBeforeLink cs then none
  let r ← kw [w!"no"] cs
  let first ← r.head?
  let stops := [w!"two", w!"three", w!"four", w!"other", w!"more", w!"less", w!"fewer", w!"longer", w!"one",
    w!"such", w!"matter", w!"further", w!"element", w!"elements", w!"later", w!"sooner", w!"doubt"]
  if (match first with | .w w => stops.contains w | _ => true) then none
  let ev : List Chunk := .w w!"every" :: r
  -- (the forms of `every`, with the variable in its place: `for every NP $x$, $x$ VP`)
  let thereNo (out : List Chunk) : Option (List Chunk) := do
    let r1 ← kw [w!"for", w!"every"] out
    let i ← r1.findIdx? fun c => match c with | .p 44 => true | _ => false
    some ([.w w!"there", .w w!"is", .w w!"no"] ++ r1.take i ++ [.w w!"such", .w w!"that"] ++ r1.drop (i + 1))
  (everySatisfies ev >>= thereNo) <|> (everyIsSent ev >>= closedScope >>= thereNo) <|> (everyHasSent ev >>= closedScope >>= thereNo) <|>
    (everyVerbSent ev >>= closedScope >>= thereNo) <|> (do
    -- `No NP is ADJ`: a noun phrase of words, with a variable of its own
    let (np, r1) ← chunksUntilV [w!"is"] r []
    if np.isEmpty || !(np.all fun c => match c with | .w _ | .p 45 => true | _ => false) then none
    let used (c : Codes) : Bool := cs.any fun ch => match ch with
      | .m ts => ts.contains (.id c)
      | _ => false
    let v ← [w!"x", w!"y", w!"z", w!"u", w!"w", w!"t", w!"s"].find? (!used ·)
    some ([.w w!"there", .w w!"is", .w w!"no"] ++ withVarAt np v ++ [.w w!"such", .w w!"that", .m [.id v]] ++ r1))

/-- Three letters, `$a$, $b$ and $c$` (with or without the comma before `and`) or `$a,b,c$`. -/
def threeLetters (cs : List Chunk) : Option (List Codes × List Chunk) :=
  (do
    let (ts, r1) ← mathChunk cs
    let parts := (Math.commaParts (ts.length + 1) 0 [] ts []).filter (!·.isEmpty)
    let vs ← parts.mapM (fun (p : List MTok) => match p with | [.id v] => some v | _ => none)
    if vs.length == 3 then some (vs, r1) else none) <|> (do
    let rec letters : Nat → List Chunk → List Codes → Option (List Codes × List Chunk)
      | 0, _, _ => none
      | f + 1, cs, acc => match cs with
        | .m [.id v] :: rest =>
          let rest' := ((punct 44 rest).getD rest)
          let rest' := (kw [w!"and"] rest').getD rest'
          if rest'.length == rest.length then some ((v :: acc).reverse, rest)
          else match rest' with
            | .m [.id _] :: _ => letters f rest' (v :: acc)
            | _ => some ((v :: acc).reverse, rest)
        | _ => none
    let (vs, r) ← letters 4 cs []
    if vs.length == 3 then some (vs, r) else none)

/-- `In every triangle with sides $a$, $b$ and $c$, [we have] CLAUSE.` (`For every`, `In a`,
`with side lengths`): the clause for all positive `a`, `b`, `c` with the triangle
inequalities, as after `Let $a$, $b$ and $c$ be the sides of a triangle.` -/
def triangleSidesSent (cs : List Chunk) : Option Sent := do
  let r ← kw [w!"in"] cs <|> kw [w!"for"] cs
  let r ← kw [w!"every"] r <|> kw [w!"a"] r <|> kw [w!"any"] r <|> kw [w!"each"] r
  let r ← kw [w!"triangle", w!"with", w!"sides"] r <|> kw [w!"triangle", w!"with", w!"side", w!"lengths"] r
  let ([a, b, c], r1) ← threeLetters r | none
  let r2 ← punct 44 r1
  let r3 := (kw [w!"we", w!"have"] r2).getD r2
  let lt (x y : MT) : MT := .chain x [(.lt, y)]
  let (x, y, z) := (MT.id a, MT.id b, MT.id c)
  let binds : List Bind := [.every [a, b, c] (.id w!"\\mathbb{R}"),
    .ifCond (.conj [lt (.num 0) x, lt (.num 0) y, lt (.num 0) z, lt x (.add y z), lt y (.add x z), lt z (.add x y)])]
  match ← sentence0 r3 with
  | .claims t bs cls => some (.claims t (binds ++ bs) cls)
  | _ => none

/-- `[Then] $n$ is not both even and odd.`: the negation of `$n$ is even and odd`, one
statement about its subject (the binders of the sentence outside). -/
def notBothSent (cs : List Chunk) : Option Sent := do
  let i ← (List.range cs.length).find? fun i => match (cs[i]? : Option Chunk), (cs[i + 1]? : Option Chunk), (cs[i + 2]? : Option Chunk) with
    | some (.w a), some (.w b), some (.w c) => a == w!"is" && b == w!"not" && c == w!"both"
    | _, _, _ => false
  let rest := cs.drop (i + 3)
  if !rest.any (fun c => match c with | .w a => a == w!"and" | _ => false) then none
  let s ← sentence0 (cs.take i ++ [.w w!"is"] ++ rest)
  match s with
  | .claims t bs [cl] =>
    if !cl.defs.isEmpty || !cl.forDefs.isEmpty then none
    let simple := match cl.clause with
      | .adjectives _ _ | .both _ | .notions _ _ false | .isA _ _ false | .pred _ _ _ | .firstOf (.pred _ _ _) _ => true
      | _ => false
    if !simple then none
    some (.claims t bs [{ cl with clause := .noneExist cl.clause }])
  | _ => none

/-- `Not every NP VP.`, `Not all NOUNS are ADJ.`: the negation of the statement about every one
of them (one statement, without definitions of its own). Also behind words that join the sentence to the text (`Then not every NP VP.`, `We have that not every NP VP.`,
`marker`). Not of two statements: in `not every NP VP or A` the words do not say whether `A` is denied too. -/
def notEverySent (cs : List Chunk) : Option Sent := do
  let (topic, r0) := marker cs
  let cs := if r0.length < cs.length then (kw [w!"that"] r0).getD r0 else r0
  if subjectBeforeLink cs then none
  let r ← kw [w!"not"] cs
  let _ ← kw [w!"every"] r <|> kw [w!"all"] r
  let s ← sentence0 r <|> (allAreSent r >>= fun r' => sentence0 r' <|> (everyIsSent r' >>= closedScope >>= sentence0)) <|>
    (everyIsSent r >>= closedScope >>= sentence0) <|> (everyHasSent r >>= closedScope >>= sentence0) <|>
    (everyVerbSent r >>= closedScope >>= sentence0)
  match s with
  | .claims t bs [cl] =>
    let two : Bool := (bs ++ cl.binds).isEmpty && match cl.clause with | .orC .. | .xorC .. | .ifThen .. | .ifClause .. => true | .both ks => ks.length > 1 | _ => false
    if !cl.defs.isEmpty || !cl.forDefs.isEmpty || !cl.cites.isEmpty || two then none
    some (.claims (if t == .none then topic else t) [] [{ cites := [], clause := .noneExist ((bs ++ cl.binds).foldr (fun b acc => Clause.under b acc) cl.clause) }])
  | _ => none

def joinWords : List Codes := [w!"and", w!"or", w!"but"]

/-- `Neither $A$ nor $B$ is REST.`: `$A$ is not REST` and `$B$ is not REST`. -/
def neitherNorSent (cs : List Chunk) : Option Sent := do
  let (topic, cs) := marker cs
  let r ← kw [w!"neither"] cs
  let i ← r.findIdx? fun c => match c with | .w w => w == w!"nor" | _ => false
  let a := r.take i
  let r1 := r.drop (i + 1)
  let j ← r1.findIdx? fun c => match c with | .w w => w == w!"is" || w == w!"are" | _ => false
  let b := r1.take j
  if a.isEmpty || b.isEmpty then none
  let rest := r1.drop (j + 1)
  if rest.any (fun c => match c with | .w w => w == w!"not" | _ => false) || hasLink rest then none
  -- (`neither $a$ nor $b$ is even and divides $c$`: `not` would be of the first verb alone)
  let verb (w : Codes) : Bool := (takesObject w && !joinWords.contains w) || (match w.reverse with | 115 :: c :: _ => c != 117 && c != 115 | _ => false)
  if (rest.zip (rest.drop 1)).any fun (a, b) => match a, b with | .w j, .w v => joinWords.contains j && verb v | _, _ => false then none
  let (c1, e1) ← clause (a ++ [.w w!"is", .w w!"not"] ++ rest)
  let (c2, e2) ← clause (b ++ [.w w!"is", .w w!"not"] ++ rest)
  if !isEnd e1 || !isEnd e2 then none
  some (.claims topic [] [{ cites := [], clause := .both [c1, c2] }])

/-- `We denote by $Z$ the WORDS.`, `Let $Z$ denote the WORDS.`, `The WORDS is denoted by $Z$.`, and `Define $Z$ to be the set of WORDS.`:
as `Let $Z$ be the WORDS.` (a symbol for an object that the words name). -/
def denoteAsLet (cs : List Chunk) : Option (List Chunk) :=
  (do
    let r ← kw [w!"we", w!"denote", w!"by"] cs <|> kw [w!"denote", w!"by"] cs <|>
      kw [w!"let", w!"us", w!"denote", w!"by"] cs <|> kw [w!"we", w!"will", w!"denote", w!"by"] cs
    let (ts, r1) ← mathChunk r
    let r2 ← kw [w!"the"] r1
    some ([.w w!"let", .m ts, .w w!"be", .w w!"the"] ++ r2)) <|>
  (do
    let r ← kw [w!"let"] cs
    let (ts, r1) ← mathChunk r
    let r2 ← kw [w!"denote", w!"the"] r1
    some ([.w w!"let", .m ts, .w w!"be", .w w!"the"] ++ r2)) <|>
  (do
    let r ← kw [w!"we", w!"define"] cs <|> kw [w!"define"] cs
    let (ts, r1) ← mathChunk r
    let r2 ← kw [w!"to", w!"be", w!"the", w!"set", w!"of"] r1 <|> kw [w!"as", w!"the", w!"set", w!"of"] r1
    some ([.w w!"let", .m ts, .w w!"be", .w w!"the", .w w!"set", .w w!"of"] ++ r2)) <|>
  -- `We denote the spectrum of $M$ by $\sigma(M)$.`
  (do
    let r ← kw [w!"we", w!"denote", w!"the"] cs <|> kw [w!"denote", w!"the"] cs <|> kw [w!"we", w!"will", w!"denote", w!"the"] cs
    let i ← (List.range r.length).reverse.find? fun i => (match (r[i]? : Option Chunk) with
      | some (Chunk.w b) => b == w!"by"
      | _ => false)
    let pre := r.take i
    let (ts, r2) ← mathChunk (r.drop (i + 1))
    if pre.isEmpty || !isEnd r2 || pre.any (fun c => match c with | .p 44 | .p 46 => true | _ => false) then none
    some ([.w w!"let", .m ts, .w w!"be", .w w!"the"] ++ pre ++ [.p 46])) <|>
  (do
    let r ← kw [w!"the"] cs
    let i ← r.findIdx? fun c => match c with | .w w => w == w!"denoted" | _ => false
    if i < 2 then none
    let pre := r.take (i - 1)
    let verb := r[i - 1]?
    if !(match verb with | some (Chunk.w w) => w == w!"is" | _ => false) then none
    let r1 ← kw [w!"by"] (r.drop (i + 1))
    let (ts, r2) ← mathChunk r1
    if !isEnd r2 then none
    if pre.any (fun c => match c with | .p 44 | .p 46 => true | _ => false) then none
    some ([.w w!"let", .m ts, .w w!"be", .w w!"the"] ++ pre ++ [.p 46]))

def sentence1 (cs : List Chunk) : Option Sent :=
  -- (`Then CLAUSE if CLAUSE'.`: the condition first, before the words after `is` would take it)
  let postIf : Option Sent := if (kw [w!"then"] cs).isSome then postIfSent cs >>= sentence0 else none
  -- (`Then CLAUSE for $0<k<p$.`, a clause in words: the condition first; a formula keeps
  -- `for` as its own condition)
  let postIf := postIf <|> (do
    let r ← kw [w!"then"] cs
    let words := r.any fun c => match c with | .w w => w != w!"for" | _ => false
    if !words then none
    postForSent cs >>= sentence0)
  -- (`A only if B.`, `A unless B.`, `A provided that B.`: the condition first, before the
  -- words after `is` would take it, `$n$ is odd only if …` as `is WORDS`)
  let postIf := postIf <|> (postCondSent cs >>= sentence0)
  -- (`For every triangle with sides $a$, $b$ and $c$, …`: before `For every NP` takes it)
  let postIf := postIf <|> triangleSidesSent cs
  match postIf with
  | some s => some s
  | none =>
  -- (a notion with a statement as its condition, where the sentence is otherwise only known
  -- to be a definition, or not read)
  let s0 := match sentence0 cs with
    | some (.notionSubject np) => (notionDefWide cs).orElse fun _ => some (.notionSubject np)
    | none => notionDefWide cs <|> asInSent cs <|> neitherNorSent cs <|> notEverySent cs <|> (noSent cs >>= sentence0) <|>
      notBothSent cs <|>
      theNounSubjSent cs <|>
      (denoteAsLet cs >>= fun cs' => sentence0 cs' <|> (letTheSent cs' >>= sentence0))
    | s => s
  match s0 with
  | some s => some s
  | none =>
    -- `INFORMAL, that is, FORMAL`: the formal restatement (a sentence of its own)
    match skipThatIs cs >>= sentence0 with
    | some s => some s
    | none =>
    -- (a sentence through a list, as one sentence; `Every NP satisfies` several statements)
    let flat := (joinList cs).getD cs
    let (_, body) := marker flat
    -- (`If $φ$, then every NP satisfies …`: the same after the hypothesis)
    let afterIf : Option (List Chunk) := do
      let r ← kw [w!"if"] body
      match r with
      | .m ts :: r1 =>
        let r2 ← punct 44 r1
        let r3 := (kw [w!"then"] r2).getD r2
        let cs' ← everySatisfies r3
        some ([.w w!"if", .m ts, .p 44, .w w!"then"] ++ cs')
      | _ => none
    -- (`every NP is … if and only if …` with nothing about the object after the link: the quantifier stays inside)
    let inside : Bool := subjectBeforeLink body
    match if inside then none else everySatisfies body <|> afterIf with
    | some cs' => sentence0 cs'
    | none =>
      match (if (joinList cs).isSome then sentence0 flat else none) with
      | some s => some s
      | none =>
        let every (f : List Chunk → Option (List Chunk)) : Option Sent := if inside then none else f body >>= closedScope >>= sentence0
        match every everyIsSent with
        | some s => some s
        | none =>
        match if inside then none else allAreSent body >>= fun cs' => sentence0 cs' <|> (everyIsSent cs' >>= closedScope >>= sentence0) with
        | some s => some s
        | none =>
        match every everyHasSent with
        | some s => some s
        | none =>
        match every everyVerbSent with
        | some s => some s
        | none =>
        match postIfSent cs >>= sentence0 with
        | some s => some s
        | none =>
        match forAllBare cs >>= sentence0 with
        | some s => some s
        | none =>
        match postForSent cs >>= sentence0 with
        | some s => some s
        | none =>
          match adjCommaSent cs >>= sentence0 with
          | some s => some s
          | none =>
            match letTheSent cs >>= sentence0 with
            | some s => some s
            | none => pluralSubjSent cs >>= sentence0

/-- `Sylow $p$-subgroup[s] [of $G$]` as `subgroup[s] [of $G$] with $p$ as Sylow prime`: the noun
`subgroup` with its complement, and the modifier that says it is a Sylow `p`-subgroup of it
(not after `number of`, a notion of its own). -/
def sylowForms : Nat → List Chunk → List Chunk → List Chunk
  | 0, _, cs => cs
  | f + 1, prev, cs =>
    match cs with
    | .w s :: .m p :: .p 45 :: .w n :: rest =>
      let afterNumber := match prev with
        | .w o :: .w nb :: _ => o == w!"of" && nb == w!"number"
        | _ => false
      if lower s == w!"sylow" && (n == w!"subgroup" || n == w!"subgroups") && !afterNumber then
        -- (a variable after the noun, `Sylow $p$-subgroup $P$ of $G$`, stays there)
        let (var, rest) : List Chunk × List Chunk := match rest with
          | .m v :: .w o :: r => if o == w!"of" then ([.m v], .w o :: r) else ([], rest)
          | _ => ([], rest)
        let (comp, rest') : List Chunk × List Chunk := match rest with
          | .w o :: .m x :: r => if o == w!"of" then ([.w o, .m x], r) else ([], rest)
          | _ => ([], rest)
        let out : List Chunk := (.w n :: var ++ comp) ++ [.w w!"with", .m p, .w w!"as", .w w!"sylow", .w w!"prime"]
        out ++ sylowForms f (out.reverse ++ prev) rest'
      else .w s :: sylowForms f (.w s :: prev) (.m p :: .p 45 :: .w n :: rest)
    | c :: rest => c :: sylowForms f (c :: prev) rest
    | [] => []

/-- `in which every chain has an upper bound` (the hypothesis of Zorn's lemma) as the modifier
`with chains bounded above`: words that do not end the noun phrase at `has`. -/
def chainForms : Nat → List Chunk → List Chunk
  | 0, cs => cs
  | f + 1, cs =>
    match cs with
    | .w a :: .w b :: .w c :: .w d :: .w e :: .w g :: .w h :: .w i :: rest =>
      if [a, b, c, d, e, g, h, i] == [w!"in", w!"which", w!"every", w!"chain", w!"has", w!"an", w!"upper", w!"bound"] then
        [.w w!"with", .w w!"chains", .w w!"bounded", .w w!"above"] ++ chainForms f rest
      else .w a :: chainForms f (.w b :: .w c :: .w d :: .w e :: .w g :: .w h :: .w i :: rest)
    | c :: rest => c :: chainForms f rest
    | [] => []

/-- `the symmetric group $S_n$`, `the alternating group $A_n$`, `the cyclic group $C_n$`: the
group with its standard name, as `the symmetric group of degree $n$` (`of order $n$` for the
cyclic group). Only the letter of that group's name is read so. -/
def namedGroupForms : Nat → List Chunk → List Chunk
  | 0, cs => cs
  | f + 1, cs =>
    match cs with
    | .w a :: .w g :: .m ts :: rest =>
      let idx : Option (Codes × List MTok) := match ts with
        | .id k :: .sym 95 :: .lb :: r => if r.getLast? == some .rb then some (k, r.dropLast) else none
        | [.id k, .sym 95, t] => some (k, [t])
        | _ => none
      let named : Option (List Chunk) := do
        let (k, x) ← idx
        if g != w!"group" || x.isEmpty then none
        if a == w!"symmetric" && k == [83] then some [.w a, .w g, .w w!"of", .w w!"degree", .m x]
        else if a == w!"alternating" && k == [65] then some [.w a, .w g, .w w!"of", .w w!"degree", .m x]
        else if a == w!"cyclic" && k == [67] then some [.w a, .w g, .w w!"of", .w w!"order", .m x]
        else none
      match named with
      | some n => n ++ namedGroupForms f rest
      | none => .w a :: namedGroupForms f (.w g :: .m ts :: rest)
    | c :: rest => c :: namedGroupForms f rest
    | [] => []

/-- `is both A and B` as `is A and B`: each of them (not `is not both A and B`, which says
that they do not both hold). -/
def dropBothAfterIs : Nat → List Chunk → List Chunk
  | 0, cs => cs
  | f + 1, cs =>
    match cs with
    | .w i :: .w b :: rest =>
      if i == w!"is" && b == w!"both" && rest.any (fun c => match c with | .w a => a == w!"and" | _ => false) then
        .w i :: dropBothAfterIs f rest
      else .w i :: dropBothAfterIs f (.w b :: rest)
    | c :: rest => c :: dropBothAfterIs f rest
    | [] => []

/-- Whether `or` or `if and only if` stands in the same clause as the place `k`: up to the next comma without such a word behind it, `then`, `that` or `if` on both sides. -/
def otherLinkNear (cs : List Chunk) (k : Nat) : Bool :=
  let word (i : Nat) : Codes := match (cs[i]? : Option Chunk) with | some (.w w) => w | _ => []
  let equiv (i : Nat) : Bool := word i == w!"iff" || (word i == w!"if" && word (i + 1) == w!"and" && word (i + 2) == w!"only") ||
    (word i == w!"if" && word (i - 1) == w!"only")
  let links (i : Nat) : Bool := word i == w!"or" || equiv i
  let next (i : Nat) : Bool := links (i + 1) || ([w!"if", w!"only", w!"exactly", w!"precisely"].contains (word (i + 1)) && links (i + 2))
  let stops (i : Nat) : Bool := (match (cs[i]? : Option Chunk) with | some (.p p) => p != 45 && !(p == 44 && next i) | _ => false) ||
    [w!"then", w!"that", w!"whenever", w!"unless", w!"when", w!"where"].contains (word i) || (word i == w!"if" && !equiv i)
  let after := ((List.range (cs.length - k)).map (k + ·)).takeWhile fun i => !stops i
  let before := (List.range k).reverse.takeWhile fun i => !stops i
  (after ++ before).any links

/-- `$f$ is continuous and not differentiable at $0$` as `$f$ is continuous and $f$ is not
differentiable at $0$`: the subject again before the negated part (one subject, one verb before
`and not`). Not next to `or` and `if and only if`, which would join one of the two alone (`$n>7$ or $n$ is even and not prime`). -/
def andNotSubj (cs : List Chunk) : List Chunk := Id.run do
  let isW (c : Option Chunk) (w : Codes) : Bool := match c with | some (.w v) => v == w | _ => false
  let some i := (List.range cs.length).find? (fun i => (match cs[i]? with | some (.m _) => true | _ => false) && isW cs[i + 1]? w!"is")
    | return cs
  let some subjC := cs[i]? | return cs
  -- (`the function $f(x)=|x|$`: with its words)
  let subjWords : List Chunk := match (if i ≥ 2 then cs[i - 2]? else none), (if i ≥ 1 then cs[i - 1]? else none) with
    | some (.w t), some (.w fn) =>
      if t == w!"the" && (fn == w!"function" || fn == w!"map") then [.w t, .w fn] else []
    | _, _ => []
  let rest := cs.drop (i + 2)
  let some j := (List.range rest.length).find? (fun j => isW rest[j]? w!"and" && isW rest[j + 1]? w!"not") | return cs
  let before := rest.take j
  if before.isEmpty || before.any (fun c => match c with
      | .w w => [w!"is", w!"are", w!"if", w!"then", w!"and", w!"or", w!"not", w!"for", w!"such"].contains w
      | .p 44 => true
      | _ => false) || otherLinkNear cs (i + 2 + j) then return cs
  return cs.take (i + 2) ++ before ++ [.w w!"and"] ++ subjWords ++ [subjC, .w w!"is"] ++ rest.drop (j + 1)

/-- `continuous but not differentiable at $0$` as `continuous and not differentiable at $0$`,
`…, but $f$ is not …` as `…, and $f$ is not …`: `but` as the conjunction it is (not `all but`,
which `not` does not follow). -/
def butAsAnd : Nat → List Chunk → List Chunk
  | 0, cs => cs
  | f + 1, cs =>
    match cs with
    | .w b :: .w n :: rest =>
      if b == w!"but" && n == w!"not" then .w w!"and" :: .w n :: butAsAnd f rest
      else .w b :: butAsAnd f (.w n :: rest)
    | .p 44 :: .w b :: .m x :: rest =>
      if b == w!"but" then .p 44 :: .w w!"and" :: .m x :: butAsAnd f rest
      else .p 44 :: .w b :: butAsAnd f (.m x :: rest)
    | c :: rest => c :: butAsAnd f rest
    | [] => []

/-- How a formula introduces an object: as an element (`1`: `x\in A`), as a subset (`2`: `A\subseteq X`), or in another way (`0`). -/
def introKind (ts : List MTok) : Nat :=
  match ts.find? fun t => match t with
    | .cmd c => [w!"in", w!"subseteq", w!"subset", w!"subsetneq", w!"colon", w!"to", w!"le", w!"leq", w!"ge", w!"geq", w!"coloneqq", w!"neq", w!"ne", w!"sim"].contains c
    | .sym c => c == 58 || c == 61 || c == 60 || c == 62
    | _ => false with
  | some (.cmd c) => if c == w!"in" then 1 else if [w!"subseteq", w!"subset", w!"subsetneq"].contains c then 2 else 0
  | _ => 0

/-- Words after `be` that begin a noun phrase of the last object, or that say nothing about it. -/
def ownPredicate : List Codes := [w!"a", w!"an", w!"the", w!"such", w!"as", w!"any", w!"some", w!"its", w!"their", w!"one", w!"two", w!"so", w!"arbitrary",
  w!"given", w!"fixed", w!"defined", w!"obtained", w!"chosen", w!"in"]

/-- `Let $x\in G$ and $y\in G$ be central.`: what stands after `be` is said of all the objects that are introduced the same way, and not of
the last one alone, as the forms of `let` would read it. Such a sentence has no reading here (`Natural.sharedStep` has one). -/
def sharedPredicate (cs : List Chunk) : Bool :=
  let rec go : List Chunk → List Nat → Bool
    | [], _ => false
    | .m ts :: r, ks => go r (introKind ts :: ks)
    | .p c :: r, ks => go r (if c == 44 then ks else [])
    | .w b :: r, ks =>
      if b == w!"and" then go r ks
      else if b == w!"be" then
        (match ks, r with
        | k :: ks', .w a :: _ => k != 0 && ks'.contains k && !ownPredicate.contains a
        | _, _ => false) || go r []
      else go r []
    | _ :: r, _ => go r []
  go cs []

/-- A sentence; or, of `INFORMAL, that is, FORMAL`, the formal restatement read with the
forms that rewrite a sentence (`…, that is, if $φ$, then every NP satisfies …`). -/
def sentence (cs : List Chunk) : Option Sent :=
  if sharedPredicate cs then none else
  let cs := if cs.any (fun c => match c with | .w s => s == w!"group" | _ => false) then
    namedGroupForms (cs.length + 1) cs else cs
  -- (`Let $a\in G$ have order $n$`, read `Let $a\in G$ are of order $n$` by the forms of `have`:
  -- `be of order $n$`)
  let cs : List Chunk := match cs with
    | .w l :: .m x :: .w a :: .w o :: rest =>
      if lower l == w!"let" && a == w!"are" && o == w!"of" then Chunk.w l :: Chunk.m x :: Chunk.w w!"be" :: Chunk.w o :: rest else cs
    | _ => cs
  let cs := if cs.any (fun c => match c with | .w s => lower s == w!"sylow" | _ => false) then
    sylowForms (cs.length + 1) [] cs else cs
  let cs := if cs.any (fun c => match c with | .w s => s == w!"chain" | _ => false) then
    chainForms (cs.length + 1) cs else cs
  let cs := if cs.any (fun c => match c with | .w s => s == w!"both" | _ => false) then
    dropBothAfterIs (cs.length + 1) cs else cs
  let cs := if cs.any (fun c => match c with | .w s => s == w!"but" | _ => false) then
    butAsAnd (cs.length + 1) cs else cs
  let cs := if cs.any (fun c => match c with | .w s => s == w!"not" | _ => false) then andNotSubj cs else cs
  -- (the range of an item of a list does not hold in the next one)
  match sentence1 cs with
  | some s => itemsApart sentence1 cs s
  | none =>
    match skipThatIs cs >>= sentence1 with
    | some s => some s
    -- (a list in the running text, `The following are equivalent: (i) $φ$; (ii) $ψ$.`: as
    -- the same list in an `enumerate`)
    | none => inlineList cs >>= fun cs => sentence1 cs >>= itemsApart sentence1 cs

/-- `[We] let $L$ denote|be the WORDS [of NP [and|of NP]]`, `[we] write $L$ for the WORDS …`,
`[we] denote by $L$ the WORDS …`: a symbol for a quantity that the article does not
define (`Sent.undefined`). Each noun phrase of an argument ends with its variable
(`a graph $G$`); the words before the first of them name the quantity. -/
def undefinedSent (cs : List Chunk) : Option Sent := do
  let cs := (kw [w!"we"] cs).getD cs
  let (lhs, r) ←
    (do
      let r ← kw [w!"let"] cs
      let (s, r1) ← formula r
      let r2 ← kw [w!"denote"] r1 <|> kw [w!"be"] r1
      some (s, r2)) <|>
    (do
      let r ← kw [w!"write"] cs
      let (s, r1) ← formula r
      let r2 ← kw [w!"for"] r1
      some (s, r2)) <|>
    (do
      let r ← kw [w!"denote", w!"by"] cs
      let (s, r1) ← formula r
      some (s, r1))
  let r ← kw [w!"the"] r
  -- the noun phrases of the arguments: `[a|an|the] WORDS $x$`, joined by `and`, `of` or commas
  let rec argsOf : Nat → List Chunk → List (List Chunk) → Option (List (List Chunk))
    | 0, _, _ => none
    | f + 1, cs, acc =>
      let cs := (kw [w!"a"] cs <|> kw [w!"an"] cs <|> kw [w!"the"] cs).getD cs
      let ws := cs.takeWhile fun c => match c with | .w w => w != w!"of" && w != w!"and" | _ => false
      -- (`graphs $G$ and $H$`: the noun of the phrase before)
      let noun : List Chunk := if !ws.isEmpty then ws else
        match acc.head? with
        | some np => np.dropLast
        | none => []
      match cs.drop ws.length with
      | .m ts :: rest =>
        if noun.isEmpty then none else
        let acc := (noun ++ [.m ts]) :: acc
        if isEnd rest then some acc.reverse else
        match (punct 44 rest >>= kw [w!"and"]) <|> kw [w!"and"] rest <|> kw [w!"of"] rest <|> punct 44 rest with
        | some rest' => argsOf f rest' acc
        | none => none
      | _ => none
  -- the words of the name: up to an `of` after which the rest is the arguments (the last
  -- such `of`: `the number of vertices of a graph $G$`), or up to the end
  let ws := r.takeWhile fun c => match c with | .w _ => true | _ => false
  let words := ws.filterMap fun c => match c with | .w w => some w | _ => none
  if words.isEmpty then none else
  if isEnd (r.drop ws.length) then
    if words.contains w!"of" then none else some (.undefined lhs words [])
  else
    let cuts := ((List.range words.length).filter fun i => words[i]? == some w!"of" && i > 0).reverse
    cuts.findSome? fun i =>
      (argsOf (r.length + 1) (r.drop (i + 1)) []).map fun args => .undefined lhs (words.take i) args

/-- The reading of a sentence as the introduction of a quantity that the article does not
define, if it has the words of one (it begins with `let`, `we`, `write` or `denote`). -/
def undefinedOf (s : Sentence) : Option Sent :=
  let first := s.toks.findSome? fun p => match p.tok with | .word w => some (lower w) | _ => none
  if !(first.any fun w => [w!"let", w!"we", w!"write", w!"denote"].contains w) then none else
  (chunks (s.toks.length + 1) s.toks []).bind undefinedSent

/-- `The center of $G$ is denoted by $C$.`, `We denote by $C$ the …`: the reading `Let $C$ be the
center of $G$.`, for a sentence whose reading (`NAME is denoted by $S$`, a constant of the
vocabulary) does not compile. -/
def denoteAlt (s : Sentence) : Option Sent := do
  if s.ctx.kind == .proof then none
  let cs ← chunks (s.toks.length + 1) s.toks []
  let cs' ← denoteAsLet cs
  sentence0 cs' <|> (letTheSent cs' >>= sentence0)

/-- `Let $y$ be the unique member of $A$.`, `Let $M$ be the unique maximal ideal of $R$.`: the object that a notion of the vocabulary names with
these words, for a sentence that does not compile as the description of a number. `the only` says the same, and `element of $A$` is `member of $A$`. -/
def uniqueAlt (s : Sentence) : Option Sent := do
  if s.ctx.kind == .proof then none
  let cs ← chunks (s.toks.length + 1) s.toks []
  let .w l :: .m v :: .w b :: .w t :: .w u :: rest := (denoteAsLet cs).getD cs | none
  if !(l == w!"let" && (b == w!"be" || b == w!"denote") && t == w!"the" && [w!"unique", w!"only"].contains u) then none
  let rest := match rest with
    | .w e :: .w o :: r => if e == w!"element" && o == w!"of" then .w w!"member" :: .w o :: r else rest
    | _ => rest
  letTheSent (.w l :: .m v :: .w w!"be" :: .w t :: .w w!"unique" :: rest) >>= sentence0

/-- The words at which the noun phrase after the `a` of a nested indefinite ends (`every
subgroup of a cyclic group is …`). -/
def nestStops : List Codes :=
  [w!"is", w!"are", w!"has", w!"have", w!"contains", w!"contain", w!"satisfies", w!"satisfy", w!"admits",
   w!"admit", w!"attains", w!"attain", w!"can", w!"does", w!"do", w!"converges", w!"converge", w!"lies",
   w!"lie", w!"belongs", w!"belong", w!"with", w!"such", w!"that", w!"which", w!"whose", w!"and", w!"or",
   w!"if", w!"iff", w!"to", w!"from", w!"of", w!"in", w!"on", w!"over", w!"for", w!"then", w!"where",
   w!"under", w!"at", w!"into", w!"onto", w!"be", w!"must", w!"will", w!"equals", w!"divides", w!"maps",
   w!"generates", w!"acts", w!"act", w!"extends", w!"extend", w!"embeds", w!"embed", w!"splits", w!"vanishes"]

/-- The noun phrase of a nested indefinite: its words (with hyphens, and a formula before a
hyphen, `$p$-group`), up to a stop; and the chunks after it. -/
def nestNP : Nat → List Chunk → List Chunk → List Chunk × List Chunk
  | 0, acc, cs => (acc.reverse, cs)
  | f + 1, acc, cs =>
    -- (`of real numbers`, `of integers` after `sequence`: part of the noun phrase)
    let numbers : List (List Codes) := [[w!"real", w!"numbers"], [w!"integers"], [w!"positive", w!"integers"],
      [w!"nonnegative", w!"integers"], [w!"rational", w!"numbers"], [w!"complex", w!"numbers"], [w!"reals"]]
    let ofNumbers : Option (List Codes) := match cs with
      | .w o :: r =>
        if o != w!"of" then none else
        numbers.find? fun ph => (r.take ph.length).map (fun c => match c with | .w w => w | _ => []) == ph &&
          (match r[ph.length]? with | some (.w w) => nestStops.contains w | some (.m _) => true | _ => true)
      | _ => none
    match ofNumbers with
    | some ph => nestNP f ((ph.reverse.map Chunk.w) ++ [.w w!"of"] ++ acc) (cs.drop (ph.length + 1))
    | none =>
    match cs with
    | .w w :: r => if nestStops.contains w then (acc.reverse, cs) else nestNP f (.w w :: acc) r
    | .p 45 :: r => nestNP f (.p 45 :: acc) r
    | .m ts :: .p 45 :: r => nestNP f (.p 45 :: .m ts :: acc) r
    | _ => (acc.reverse, cs)

/-- The words of a noun phrase before a complement (`compact subset` of `compact subset of a
Hausdorff space`): words and hyphens only. -/
def plainWords (cs : List Chunk) : Bool :=
  !cs.isEmpty && cs.all fun c => match c with
    | .w w => !nestStops.contains w
    | .p 45 => true
    | _ => false

/-- Whether the word is a plural, `primes`. -/
def pluralWord (w : Codes) : Bool :=
  (w.getLast? == some 115 && ![w!"ss", w!"us", w!"is"].contains (w.drop (w.length - 2))) || w == w!"people"

/-- The first `PREP a NP` after the words of a noun phrase, with `PREP` one of `of`, `on`,
`in`, `over`, `from`: the words before it, the preposition, the inner noun phrase, the
variable written after it (if any), and the chunks after. -/
def nestSplit (cs : List Chunk) : Option (List Chunk × Codes × List Chunk × Option Codes × List Chunk) := do
  let preps := [w!"of", w!"on", w!"in", w!"over", w!"from"]
  let i0 ← cs.findIdx? fun c => match c with
    | .w w => preps.contains w
    | .p 45 => false
    | _ => true
  -- (`vector space of dimension $n$ over a field`: a phrase with a formula before the nested
  -- noun phrase, the first preposition before an article)
  let i ← if plainWords (cs.take i0) && (match cs[i0 + 1]? with | some (.w d) => d == w!"a" || d == w!"an" | _ => false) then some i0
    else (List.range cs.length).find? fun k => k > 0 &&
      (match (cs[k]? : Option Chunk), (cs[k + 1]? : Option Chunk) with
        | some (.w p), some (.w d) => preps.contains p && (d == w!"a" || d == w!"an")
        | _, _ => false) &&
      (cs.take k).all (fun c => match c with
        | .w w => ![w!"with", w!"such", w!"that", w!"which", w!"where", w!"and", w!"a", w!"an", w!"the"].contains w
        | .p p => p == 45
        | .m _ => true
        | _ => false) &&
      (match cs.head? with | some (.w _) => true | _ => false)
  let front := cs.take i
  if !(plainWords front || i != i0) then none
  let .w prep := (← cs[i]?) | none
  let det ← cs[i + 1]?
  if !(match det with | .w d => d == w!"a" || d == w!"an" | _ => false) then none
  let (np, after) := nestNP (cs.length + 1) [] (cs.drop (i + 2))
  if !(match np.getLast? with | some (.w _) => true | _ => false) then none
  match after with
  | .m [.id v] :: r => some (front, prep, np, some v, r)
  | _ => some (front, prep, np, none, after)

/-- A letter for the object of a nested indefinite: not among `avoid` nor in the sentence. -/
def nestVar (avoid : List Codes) (cs : List Chunk) (k : Nat := 0) : Codes :=
  let used : List Codes := avoid ++ cs.flatMap fun c => match c with
    | .m ts | .d ts _ => ts.filterMap fun t => match t with | .id v => some v | _ => none
    | _ => []
  let free := [w!"X", w!"Y", w!"Z", w!"W", w!"U", w!"V", w!"T", w!"S", w!"Q", w!"P", w!"M", w!"N"].filter (!used.contains ·)
  free[k]?.getD w!"X"

/-- `a`, `an`. -/
def isIndef (c : Chunk) : Bool := match c with
  | .w d => d == w!"a" || d == w!"an"
  | _ => false

/-- The complements after a nested noun phrase that introduce their own objects (`of a
topological space` after `connected subset`), each with its letter if written: the chunks of
the chain, and the chunks after it. -/
def nestChain : Nat → List Chunk → List Chunk × List Chunk
  | 0, cs => ([], cs)
  | f + 1, cs =>
    match cs with
    | .w p :: a :: r =>
      if [w!"of", w!"on", w!"in", w!"over"].contains p && isIndef a then
        let (np, after) := nestNP (r.length + 1) [] r
        if !(match np.getLast? with | some (.w _) => true | _ => false) then ([], cs) else
        let (v, after) : List Chunk × List Chunk := match after with
          | .m [.id x] :: r' => ([.m [.id x]], r')
          | _ => ([], after)
        let (more, rest) := nestChain f after
        ([.w p, a] ++ np ++ v ++ more, rest)
      else ([], cs)
    | _ => ([], cs)

/-- The variables of `Let $u$ and $v$ be …` (formulas joined by `and` and commas): their
chunks, and the chunks after them. -/
def letVars : Nat → List Chunk → List Chunk → Option (List Chunk × List Chunk)
  | 0, _, _ => none
  | f + 1, acc, cs =>
    match cs with
    | .m [.id v] :: .w a :: r => if a == w!"and" then letVars f (acc ++ [.m [.id v], .w a]) r
        else if acc.isEmpty then none else some (acc ++ [.m [.id v]], .w a :: r)
    | .m [.id v] :: .p 44 :: r => letVars f (acc ++ [.m [.id v], .p 44]) r
    | _ => none

/-- The nouns of maps whose signature's letters are objects of a kind (`Let
$\varphi\colon G\to H$ be a group homomorphism`: `G` and `H` are groups). -/
def sigKinds : List (List Codes × List Codes) :=
  [([w!"group", w!"homomorphism"], [w!"group"]), ([w!"homomorphism", w!"of", w!"groups"], [w!"group"]),
   ([w!"group", w!"isomorphism"], [w!"group"]), ([w!"isomorphism", w!"of", w!"groups"], [w!"group"]),
   ([w!"ring", w!"homomorphism"], [w!"ring"]), ([w!"homomorphism", w!"of", w!"rings"], [w!"ring"]),
   ([w!"ring", w!"isomorphism"], [w!"ring"]),
   ([w!"linear", w!"map"], [w!"vector", w!"space"]), ([w!"linear", w!"transformation"], [w!"vector", w!"space"]),
   ([w!"linear", w!"operator"], [w!"vector", w!"space"]), ([w!"linear", w!"isomorphism"], [w!"vector", w!"space"]),
   ([w!"continuous", w!"map"], [w!"topological", w!"space"]), ([w!"homeomorphism"], [w!"topological", w!"space"]),
   ([w!"continuous", w!"bijection"], [w!"topological", w!"space"]), ([w!"open", w!"map"], [w!"topological", w!"space"]),
   ([w!"isometry"], [w!"metric", w!"space"]), ([w!"isometric", w!"embedding"], [w!"metric", w!"space"]),
   ([w!"contraction"], [w!"metric", w!"space"]),
   ([w!"monotone", w!"map"], [w!"partially", w!"ordered", w!"set"]),
   ([w!"order-preserving", w!"map"], [w!"partially", w!"ordered", w!"set"])]

/-- The formula of `the OP of two NOUNS` for its two objects: `$X\cap Y$`. -/
def twoOp (op : Codes) (x y : Codes) : Option (List MTok) :=
  if op == w!"intersection" then some [.id x, .cmd w!"cap", .id y]
  else if op == w!"union" then some [.id x, .cmd w!"cup", .id y]
  else if op == w!"product" then some [.id x, .cmd w!"times", .id y]
  else if op == w!"sum" then some [.id x, .sym 43, .id y]
  else if op == w!"difference" then some [.id x, .sym 45, .id y]
  else if op == w!"composition" then some [.id x, .cmd w!"circ", .id y]
  else none

/-- The words before `is`, cut in front of its subject: `Then $n>3$, and` and `$n$` for `Then $n>3$ and $n$ is even or odd`. What a conjunction joins to a statement, and what
stands behind `then`, `if` or `since`, is a statement of its own; `the sum of $a$ and $b$` is one subject. -/
def lastSubject (cs : List Chunk) : List Chunk × List Chunk :=
  let isWord (ws : List Codes) (ch : Chunk) : Bool := match ch with | .w w => ws.contains w | _ => false
  let states (a : List Chunk) : Bool :=
    let verb := a.any (isWord [w!"are", w!"has", w!"have", w!"holds", w!"hold", w!"exists", w!"exist", w!"converges", w!"diverges", w!"divides", w!"satisfies", w!"contains",
      w!"vanishes", w!"equals", w!"admits", w!"belongs", w!"lies"])
    let a := a.dropWhile (isWord [w!"hence", w!"thus", w!"so", w!"moreover", w!"therefore", w!"also"])
    -- (`every integer $n>3$ and …`: a noun phrase)
    verb || (!a.head?.any (isWord [w!"every", w!"each", w!"any", w!"all", w!"the", w!"a", w!"an", w!"some", w!"no", w!"both"]) && a.any fun ch => match ch with
      | .m ts => (match readFormula ts with | some (.chain ..) => true | _ => false)
      -- (a display with a relation)
      | .d ts _ => ts.any fun t => (Math.relOf t).isSome
      | _ => false)
  let start := (List.range cs.length).foldl (fun s k => match cs[k]? with
    | some ch =>
      if isWord [w!"then", w!"if", w!"iff", w!"whenever", w!"when", w!"unless", w!"provided", w!"because", w!"since", w!"implies"] ch then k + 1
      else if (isWord [w!"and", w!"or", w!"but"] ch || (match ch with | .p 44 => true | _ => false)) && ((s == k && s > 0) || states ((cs.take k).drop s)) then k + 1 else s
    | none => s) 0
  let front := cs.take start
  let front := match front.reverse with
    | .w w :: r => if w == w!"and" && !(r.head?.any fun ch => match ch with | .p 44 => true | _ => false) then r.reverse ++ [.p 44, .w w] else front
    | _ => front
  (front, cs.drop start)

/-- One step of reading nested indefinites and the idioms around them, as sentences with
more variables. An indefinite inside `every`, `let` or `the` is universal: its object is one
more variable, bound as widely as the noun phrase around it.

* `Every subgroup of a cyclic group is cyclic.`: `For every cyclic group $X$, every subgroup
  of $X$ is cyclic.`; `every continuous map from a compact space to a Hausdorff space …`:
  `for every compact space $X$ and every Hausdorff space $Y$, every continuous map
  $f\colon X\to Y$ …`;
* `The center of a group $G$ is …`: `For every group $G$, the center of $G$ is …`;
* `For every subgroup $H$ of a cyclic group, …`: `For every cyclic group $X$ and every
  subgroup $H$ of $X$, …`;
* `Let $H$ be a subgroup of a cyclic group.`: `Let $X$ be a cyclic group and let $H$ be a
  subgroup of $X$.`; `Let $f\colon X\to Y$ be a continuous bijection from a compact space to a
  Hausdorff space.`, `Let $T\colon V\to V$ be a linear operator on a finite-dimensional
  vector space.`: the letters of the signature are those objects;
* `Let $\varphi\colon G\to H$ be a group homomorphism.`, with `G` and `H` new letters: `Let
  $G$ be a group, let $H$ be a group and let …` (`sigKinds`);
* `Let $G$ be a group of order $p^2$, where $p$ is a prime.`: `Let $p$ be a prime and let $G$
  be a group of order $p^2$.`; `Let $p$ be a prime dividing $n$.`: `… with $p\mid n$`;
* `The intersection of two normal subgroups of $G$ is …`: `For all normal subgroups $X$ and
  $Y$ of $G$, $X\cap Y$ is …` (`union`, `product`);
* `The continuous image of a compact space is compact.`: `For every compact space $X$, every
  topological space $Y$ and every continuous map $f\colon X\to Y$, the image of $f$ is
  compact.`;
* in a statement, `A metric space is compact if and only if it is sequentially compact.`:
  `For every metric space $X$, $X$ is compact if and only if $X$ is sequentially compact.`

`avoid`: the letters in use; `generic`: the sentence states a result (not a definition). -/
def nestedIndef (avoid : List Codes) (generic : Bool) (cs : List Chunk) : Option (List Chunk) :=
  if subjectBeforeLink cs then none else
  let sig (f x y : Codes) : Chunk := .m [.id f, .sym 58, .id x, .cmd w!"to", .id y]
  let fresh (k : Nat) : Codes := nestVar avoid cs k
  let mapLetter (xs : List Codes) : Codes := ([w!"f", w!"g", w!"h", w!"\\varphi"].find? fun c =>
    !(avoid ++ xs).contains c && !cs.any (fun ch => match ch with | .m ts => ts.contains (.id c) | _ => false)).getD w!"f"
  let plain (ws : List Chunk) : List Codes := ws.filterMap fun c => match c with | .w w => some w | _ => none
  -- `every NP1 PREP a NP2 …`
  let quant : Option (List Chunk) := do
    let .w q :: rest := cs | none
    if ![w!"every", w!"each", w!"any"].contains q then none
    let (front, prep, np, v?, after) ← nestSplit rest
    let x := v?.getD (fresh 0)
    if prep == w!"from" then
      let .w t :: a2 :: r2 := after | none
      if t != w!"to" || !isIndef a2 then none
      let (np2, after2) := nestNP (r2.length + 1) [] r2
      if np2.isEmpty then none
      let (y, after2) := match after2 with
        | .m [.id v] :: r => (v, r)
        | _ => (fresh 1, after2)
      some ([.w w!"for", .w w!"every"] ++ np ++ [.m [.id x], .w w!"and", .w w!"every"] ++ np2 ++ [.m [.id y], .p 44, .w q] ++
        front ++ [sig (mapLetter [x, y]) x y] ++ after2)
    else
      -- (`every divisor of an integer $n>1$`: the letter with its condition)
      let (x, own, after) : Codes × Chunk × List Chunk := match v?, after with
        | none, .m (.id v :: t :: ts) :: r => match nounMath (.id v :: t :: ts) with
          | some ([_], _) => (v, .m (.id v :: t :: ts), r)
          | _ => (x, .m [.id x], after)
        | _, _ => (x, .m [.id x], after)
      let (chain, after) := nestChain 4 after
      -- (the object of the noun phrase, with a letter: `For every cyclic group $X$ and every
      -- subgroup $Y$ of $X$, $Y$ is cyclic.`)
      let y := fresh 1
      -- (what stands between the noun phrases and the verb is a part of the first one: `every subgroup of a group $G$ of index $2$ is …`)
      let verbs : List Codes := statementVerbs ++ [w!"admits", w!"attains", w!"converges", w!"diverges", w!"vanishes", w!"equals", w!"exceeds"]
      let (more, after) := (chunksUntilV verbs after []).getD ([], after)
      some ([.w w!"for", .w w!"every"] ++ np ++ [own] ++ chain ++ [.w w!"and", .w w!"every"] ++ front ++
        [.m [.id y], .w prep, .m [.id x]] ++ more ++ [.p 44, .m [.id y]] ++ after)
  -- `the continuous image of a NP is …`
  let image : Option (List Chunk) := do
    let r ← kw [w!"the", w!"continuous", w!"image", w!"of"] cs
    let .w a :: r1 := r | none
    if !isIndef (.w a) then none
    let (np, after) := nestNP (r1.length + 1) [] r1
    if np.isEmpty then none
    let x := fresh 0
    let y := fresh 1
    let f := mapLetter [x, y]
    some ([.w w!"for", .w w!"every"] ++ np ++ [.m [.id x], .p 44, .w w!"every", .w w!"topological", .w w!"space", .m [.id y],
      .w w!"and", .w w!"every", .w w!"continuous", .w w!"map", sig f x y, .p 44, .w w!"the", .w w!"image", .w w!"of", .m [.id f]] ++ after)
  -- `the OP of two NOUNS [of $G$] …`
  let two : Option (List Chunk) := do
    let .w t :: .w op :: .w o :: .w n :: r := cs | none
    if t != w!"the" || o != w!"of" || n != w!"two" then none
    let (np, after) := nestNP (r.length + 1) [] r
    if np.isEmpty then none
    -- (the complement of the noun, `of $G$`, or a chain `of a group`)
    let (comp, after) : List Chunk × List Chunk := match after with
      | .w p :: .m g :: r' => if [w!"of", w!"in", w!"over"].contains p then ([.w p, .m g], r') else ([], after)
      | _ => nestChain 4 after
    let x := fresh 0
    let y := fresh 1
    -- (the object of an indefinite complement, `of a topological space`: one, for both)
    let (pre, comp) : List Chunk × List Chunk := match comp with
      | .w p :: a :: rest =>
        if !isIndef a then ([], comp) else
        let words := rest.takeWhile fun ch => match ch with | .w _ | .p 45 => true | _ => false
        let (z, more) := match rest.drop words.length with
          | .m [.id v] :: m => (v, m)
          | m => (fresh 2, m)
        if !more.isEmpty then ([], comp) else
        ([.w w!"for", .w w!"every"] ++ words ++ [.m [.id z], .w w!"and"], [.w p, .m [.id z]])
      | _ => ([], comp)
    -- (`the product of two continuous functions`: of values, `$X\cdot Y$`)
    let ofValues := match np.getLast? with
      | some (.w w) => [w!"functions", w!"polynomials", w!"maps"].contains w
      | _ => false
    let fm ← if op == w!"product" && ofValues then some [.id x, .cmd w!"cdot", .id y] else twoOp op x y
    -- (a collective adjective, `two consecutive integers`, `two distinct primes`: both objects
    -- with it, `for all consecutive integers $X$ and $Y$`)
    if pre.isEmpty && !(collectiveWords 8 np).2.isEmpty then
      return [.w w!"for", .w w!"all"] ++ np ++ [.m [.id x], .w w!"and", .m [.id y]] ++ comp ++ [.p 44, .m fm] ++ after
    -- (each object with its own binder: `for every normal subgroup $X$ of $G$ and every
    -- normal subgroup $Y$ of $G$`)
    -- (the noun in the singular: the word before its complement, `sets of real numbers`)
    let hi := match np.findIdx? (fun ch => match ch with | .w w => [w!"of", w!"with", w!"in", w!"on", w!"over"].contains w | _ => false) with
      | some k => if k > 0 then k - 1 else np.length - 1
      | none => np.length - 1
    let .w last := (← np[hi]?) | none
    let one := np.take hi ++ [.w ((DefForm.singular last).getD last)] ++ np.drop (hi + 1)
    let lead := if pre.isEmpty then [.w w!"for", .w w!"every"] else pre ++ [.w w!"every"]
    some (lead ++ one ++ [.m [.id x]] ++ comp ++ [.w w!"and", .w w!"every"] ++ one ++ [.m [.id y]] ++ comp ++
      [.p 44, .m fm] ++ after)
  -- `the FRONT of a NP …`
  let theOf : Option (List Chunk) := do
    let .w t :: rest := cs | none
    if t != w!"the" then none
    let (front, prep, np, v?, after) ← nestSplit rest
    if prep != w!"of" then none
    if [[w!"set"], [w!"class"], [w!"number"], [w!"continuous", w!"image"]].contains (plain front) then none
    let x := v?.getD (fresh 0)
    let (chain, after) := nestChain 4 after
    -- (`the square of an integer is even if and only if $a>1$`: not about each integer)
    if hasLink after && !speaksOf [.id x] ((List.range after.length).find? (fun i => (anyKw linkWords (after.drop i)).isSome) |>.elim [] after.drop) then none
    -- (`its` after it is the object's: `the rank of a matrix equals the rank of its transpose`)
    let after := DefForm.resolveIt x (after.length + 1) after
    -- (`the square of an odd integer`: `$X^2$`, `the cube`: `$X^3$`)
    let power : Option Nat := match plain front with
      | [f] => if f == w!"square" then some 2 else if f == w!"cube" then some 3 else none
      | _ => none
    if let some k := power then
      return [.w w!"for", .w w!"every"] ++ np ++ [.m [.id x]] ++ chain ++ [.p 44, .m [.id x, .sym 94, .digit k]] ++ after
    some ([.w w!"for", .w w!"every"] ++ np ++ [.m [.id x]] ++ chain ++ [.p 44, .w w!"the"] ++ front ++ [.w w!"of", .m [.id x]] ++ after)
  -- `for every NP1 $v$ PREP a NP3 …, …`
  let forEvery : Option (List Chunk) := do
    let .w fo :: .w q :: rest := cs | none
    if fo != w!"for" || ![w!"every", w!"each", w!"all", w!"any"].contains q then none
    let i ← rest.findIdx? fun c => match c with | .m _ => true | _ => false
    let np1 := rest.take i
    if !plainWords np1 then none
    let (vars, r1) ← match letVars 6 [] (rest.drop i) with
      | some (vs, r) => some (vs, r)
      | none => match rest.drop i with
        | .m [.id v] :: r => some ([Chunk.m [.id v]], r)
        | _ => none
    let .w prep :: a :: r2 := r1 | none
    if ![w!"of", w!"on", w!"in", w!"over"].contains prep || !isIndef a then none
    let (np3, after) := nestNP (r2.length + 1) [] r2
    if !(match np3.getLast? with | some (.w _) => true | _ => false) then none
    let (y, after) := match after with
      | .m [.id v] :: r => (v, r)
      | _ => (fresh 0, after)
    let (chain, after) := nestChain 4 after
    -- (several variables: each with its own binder, `every vector $x$ in $X$ and every vector $y$
    -- in $X$`)
    let names := vars.filterMap fun c => match c with | .m [.id v] => some v | _ => none
    if names.length > 1 then
      let .w last := (← np1.getLast?) | none
      let one := np1.dropLast ++ [.w ((DefForm.singular last).getD last)]
      let each := names.map fun v => [.w w!"every"] ++ one ++ [.m [.id v], .w prep, .m [.id y]]
      some ([.w w!"for", .w w!"every"] ++ np3 ++ [.m [.id y]] ++ chain ++ [.w w!"and"] ++
        (each.intersperse [.w w!"and"]).flatten ++ after)
    else
    some ([.w w!"for", .w w!"every"] ++ np3 ++ [.m [.id y]] ++ chain ++ [.w w!"and", .w q] ++ np1 ++ vars ++ [.w prep, .m [.id y]] ++ after)
  -- `Every group of order $p$, where $p$ is a prime, is cyclic.`: `For every prime $p$, every
  -- group of order $p$ is cyclic.`
  let whereMid : Option (List Chunk) := do
    let .w q :: _ := cs | none
    if ![w!"every", w!"each", w!"any"].contains q then none
    let i ← (List.range cs.length).find? fun i => match (cs[i]? : Option Chunk), (cs[i + 1]? : Option Chunk) with
      | some (.p 44), some (.w w) => w == w!"where"
      | _, _ => false
    let .m [.id v] :: .w is :: a :: r1 := cs.drop (i + 2) | none
    if is != w!"is" || !isIndef a then none
    -- (`Every integer $n$, where $n$ is a prime, …`: a condition on the object of the phrase itself)
    if (match npFormula (cs.take i) with | some ([.id w], false) => w == v | _ => false) then none
    let np := r1.takeWhile fun ch => match ch with | .w _ | .p 45 => true | _ => false
    if np.isEmpty then none
    let .p 44 :: after := r1.drop np.length | none
    some ([.w w!"for", .w w!"every"] ++ np ++ [.m [.id v], .p 44] ++ cs.take i ++ after)
  -- `Let VARS be a NP1 PREP a NP2 …`
  let letB : Option (List Chunk) := do
    let r ← kw [w!"let"] cs
    let (vars, r1) ← match letVars 6 [] r with
      | some (vs, r') => some (vs, r')
      | none => match r with
        | .m ts :: r' => some ([Chunk.m ts], r')
        | _ => none
    let r2 ← kw [w!"be"] r1
    let .w det :: r3 := r2 | none
    let indef := det == w!"a" || det == w!"an"
    -- (several variables: a plural noun phrase without an article)
    let (det?, r3) : List Chunk × List Chunk := if indef then ([.w det], r3) else ([], .w det :: r3)
    if vars.length > 1 && indef then none
    let one : Option (List MTok) := match vars with
      | [.m ts] => some ts
      | _ => none
    -- `Let $T\colon V\to W$ be a linear map between finite-dimensional vector spaces`: both
    -- letters of the signature objects of the noun (in the singular), then the map
    let between : Option (List Chunk) := do
      let .sig _ (.id d) (.id c) ← one.bind readSig | none
      if d == c then none
      let i ← r3.findIdx? fun ch => match ch with | .w w => w == w!"between" | _ => false
      let front := r3.take i
      let np := (r3.drop (i + 1)).takeWhile fun ch => match ch with | .w w => w != w!"and" && w != w!"with" | .p 45 => true | _ => false
      let after := (r3.drop (i + 1)).drop np.length
      let .w last ← np.getLast? | none
      if !(last.length > 1 && last.getLast? == some 115) then none
      let sing := np.dropLast ++ [.w last.dropLast]
      some ([.w w!"let", .m [.id d], .w w!"be", .w w!"a"] ++ sing ++ [.p 44, .w w!"let", .m [.id c], .w w!"be", .w w!"a"] ++ sing ++
        [.w w!"and", .w w!"let", .m (one.getD []), .w w!"be"] ++ det? ++ front ++ after)
    if let some r := between then return r
    let (front, prep, np, v?, after) ← nestSplit r3
    match one.bind readSig with
    | some (.sig _ (.id d) (.id c)) =>
      let vts := one.getD []
      if prep == w!"from" then
        let .w t :: a2 :: r4 := after | none
        if t != w!"to" || !isIndef a2 || d == c then none
        let (np2, after2) := nestNP (r4.length + 1) [] r4
        if np2.isEmpty || v?.isSome then none
        some ([.w w!"let", .m [.id d], .w w!"be", .w w!"a"] ++ np ++ [.p 44, .w w!"let", .m [.id c], .w w!"be", .w w!"a"] ++
          np2 ++ [.w w!"and", .w w!"let", .m vts, .w w!"be"] ++ det? ++ front ++ after2)
      else if prep == w!"on" && d == c && v?.isNone then
        some ([.w w!"let", .m [.id d], .w w!"be", .w w!"a"] ++ np ++ [.w w!"and", .w w!"let", .m vts, .w w!"be"] ++ det? ++
          front ++ after)
      else none
    | _ =>
      if prep == w!"from" then none
      let x := v?.getD (fresh 0)
      let (chain, after) := nestChain 4 after
      -- (`a linear operator on a vector space`: a map of it into itself)
      let endo := prep == w!"on" && (match front.getLast? with
        | some (.w w) => [w!"operator", w!"endomorphism", w!"transformation", w!"automorphism"].contains w
        | _ => false)
      match vars, endo with
      | [.m [.id v]], true =>
        some ([.w w!"let", .m [.id x], .w w!"be", .w w!"a"] ++ np ++ chain ++ [.w w!"and", .w w!"let", sig v x x, .w w!"be"] ++ det? ++
          front ++ after)
      | _, _ =>
        some ([.w w!"let", .m [.id x], .w w!"be", .w w!"a"] ++ np ++ chain ++ [.w w!"and", .w w!"let"] ++ vars ++ [.w w!"be"] ++ det? ++
          front ++ [.w prep, .m [.id x]] ++ after)
  -- `Let $\varphi\colon G\to H$ be a group homomorphism`, with new letters `G`, `H` (also in a later
  -- `let`, `… and let $T\colon V\to W$ be a linear map`)
  let sigLet : Option (List Chunk) := do
    let k ← (List.range cs.length).find? fun k => match (cs[k]? : Option Chunk), (cs[k + 1]? : Option Chunk) with
      | some (.w l), some (.m ts) => l == w!"let" && (readSig ts).isSome
      | _, _ => false
    let .m vts := (← cs[k + 1]?) | none
    let .sig _ (.id d) (.id c) ← readSig vts | none
    let r2 ← kw [w!"be"] (cs.drop (k + 2))
    let .w det :: r3 := r2 | none
    if !isIndef (.w det) then none
    let ws := r3.takeWhile fun ch => match ch with | .w _ | .p 45 => true | _ => false
    let words := (plain ws).filter (· != w!"-")
    let kind ← sigKinds.findSome? fun (n, k) => if words.length ≥ n.length && words.drop (words.length - n.length) == n then some k else none
    let before : List Codes := (cs.take k).flatMap fun ch => match ch with
      | .m ts => ts.filterMap fun t => match t with | .id v => some v | _ => none
      | _ => []
    let news := ([d, c].eraseDups).filter fun v => !avoid.contains v && !before.contains v
    if news.isEmpty then none
    let kindCs : List Chunk := kind.map Chunk.w
    let lets := news.flatMap fun v => [.w w!"let", .m [.id v], .w w!"be", .w w!"a"] ++ kindCs ++ [.p 44]
    some (cs.take k ++ lets.dropLast ++ [.w w!"and"] ++ cs.drop k)
  -- `Let …, where $v$ is a NP.`
  let whereB : Option (List Chunk) := do
    let _ ← kw [w!"let"] cs
    let i ← (List.range cs.length).find? fun i => match (cs[i]? : Option Chunk), (cs[i + 1]? : Option Chunk) with
      | some (.p 44), some (.w w) => w == w!"where"
      | _, _ => false
    let head := cs.take i
    -- (each part, `$v$ is a NP` or a condition `$n\ge1$`, joined by `and`: `where $p$ is a
    -- prime and $n\ge1$`)
    let rec parts : Nat → List Chunk → Option (List (List Chunk))
      | 0, _ => none
      | k + 1, r =>
        let one : Option (List Chunk × List Chunk) := match r with
          | .m [.id v] :: .w is :: a :: r1 =>
            if is != w!"is" || !isIndef a then none else
            let np := r1.takeWhile fun ch => match ch with | .w w => w != w!"and" | .p 45 => true | _ => false
            if np.isEmpty then none else some ([.w w!"let", .m [.id v], .w w!"be", a] ++ np, r1.drop np.length)
          | .m ts :: r1 => some ([.w w!"let", .m ts], r1)
          | _ => none
        match one with
        | some (p, rest) =>
          if isEnd rest then some [p] else
          match rest with
          | .w w :: rest' => if w == w!"and" then (parts k rest').map (p :: ·) else none
          | _ => none
        | none => none
    let ps ← parts 6 (cs.drop (i + 2))
    let ids (ts : List MTok) : List Codes := ts.filterMap fun t => match t with | .id v => some v | _ => none
    -- (`Let $m$ and $n$ be integers, where $n\ne0$.`: a condition on a letter that the sentence itself introduces does not stand in front of it, `Natural.ownWhereStep`)
    let own : List Codes := (head.foldl (fun (acc : Bool × List Codes) ch => match ch with
      | .w w => (w == w!"let" || (acc.1 && w == w!"and"), acc.2)
      | .p c => (acc.1 && c == 44, acc.2)
      | .m ts => (acc.1, if acc.1 then acc.2 ++ headNames ts else acc.2)
      | _ => (false, acc.2)) (false, [])).2
    if ps.any (fun p => match p with
      | [.w _, .m ts] => (ids ts).any own.contains
      | .w _ :: .m [.id v] :: _ => own.contains v
      | _ => false) then none
    -- (a condition on the letter of the part before, `where $G$ is a finite group and $|G|=6$`:
    -- `with` it)
    let merged := ps.foldl (fun (acc : List (List Chunk)) p => match p, acc.getLast? with
      | [.w _, .m ts], some prev =>
        let bound := prev.filterMap fun ch => match ch with | .m [.id v] => some v | _ => none
        if !(ids ts).isEmpty && (ids ts).all bound.contains && prev.length > 2 then acc.dropLast ++ [prev ++ [.w w!"with", .m ts]]
        else acc ++ [p]
      | _, _ => acc ++ [p]) []
    let lets := merged.foldr (fun p acc => p ++ [.w w!"and"] ++ acc) []
    some (lets ++ head ++ [.p 46])
  -- `Let $p$ be a NP dividing $X$.`
  let dividing : Option (List Chunk) := do
    let _ ← kw [w!"let"] cs
    let i ← cs.findIdx? fun ch => match ch with | .w w => w == w!"dividing" | _ => false
    -- (the variable of the latest `let $v$ be` before it)
    let j ← (List.range i).reverse.find? fun j => match (cs[j]? : Option Chunk), (cs[j + 1]? : Option Chunk), (cs[j + 2]? : Option Chunk) with
      | some (.w l), some (.m [.id _]), some (.w b) => l == w!"let" && b == w!"be"
      | _, _, _ => false
    let .m [.id v] := (← cs[j + 1]?) | none
    let .m x :: rest := cs.drop (i + 1) | none
    some (cs.take i ++ [.w w!"with", .m ([.id v, .cmd w!"mid"] ++ x)] ++ rest)
  -- `A NP is …`, `A NP $X$ is … if and only if it is …` (in a statement)
  let genericB : Option (List Chunk) := do
    if !generic then none
    let .w a :: rest := cs | none
    -- (`converges if and only if it is …`: `is convergent`, as the lexer reads it)
    let rest := match rest.findIdx? (fun ch => match ch with | .w w => w == w!"is" || w == w!"converges" || w == w!"diverges" | _ => false) with
      | some k => match rest[k]? with
        | some (.w v) =>
          if v == w!"converges" || v == w!"diverges" then
            rest.take k ++ [Chunk.w w!"is", Chunk.w (if v == w!"converges" then w!"convergent" else w!"divergent")] ++ rest.drop (k + 1)
          else rest
        | _ => rest
      | none => rest
    let every := [w!"every", w!"each", w!"any"].contains a
    if !isIndef (.w a) && !every then none
    let j ← rest.findIdx? fun ch => match ch with | .w w => w == w!"is" | .m _ => false | .p 45 => false | _ => true
    let np := rest.take j
    let .w is :: _ := rest.drop j | none
    if is != w!"is" then none
    -- (`every` only with `it` after it: `Every subset of $\mathbb{R}$ is compact if and only if it
    -- is closed and bounded.`)
    if every && !(rest.drop j).any (fun c => match c with | .w w => w == w!"it" || w == w!"its" | _ => false) then none
    -- (the letter of the noun, `a real number $x$`, and no `\mathbb{R}`. Behind `divisor of` or `integer greater than` a formula is the object of these
    -- words, and the noun has no letter. Behind `group of order` it is the order, and not behind `set of real numbers`)
    let named : Option Codes := match np.getLast? with
      | some (.m [.id v]) => if v.head? == some 92 || !namesObject np.dropLast.reverse then none else some v
      | _ => none
    let inside : Bool := named.isSome && np.any (fun ch => match ch with | .w w => takesObject w | _ => false) &&
      !(match np.dropLast.getLast? with | some (.w w) => pluralWord w | _ => false)
    if inside then none
    let np := if named.isSome then np.dropLast else np
    let x := named.getD (fresh 0)
    let body := DefForm.resolveIt x (rest.length + 1) (rest.drop j)
    -- (`an element of $A$ is positive and $A$ is not empty`: the second statement is not one about each element, `closedScope`)
    let about (np : List Chunk) : Option (List Chunk) := closedScope ([.w w!"for", .w w!"every"] ++ np ++ [.p 44, .m [.id x]] ++ body)
    if plainWords np then return ← about (np ++ [.m [.id x]])
    -- (a complement of words, `a sequence of real numbers`: the letter after the noun phrase)
    if np.all (fun ch => match ch with | .w _ | .p 45 => true | _ => false) &&
        (np.head?.map fun ch => match ch with | .w w => w != w!"of" | _ => false).getD false then
      return ← about (np ++ [.m [.id x]])
    -- (a complement with a formula, `a subset of $\mathbb{R}$`: the letter after the noun's words)
    let k ← np.findIdx? fun ch => match ch with | .w w => w == w!"of" || w == w!"in" | _ => false
    let head := np.take k
    if head.isEmpty || !plainWords head then none
    if !(match np.drop k with | [.w _, .m _] => true | _ => false) then none
    about (head ++ [.m [.id x]] ++ np.drop k)
  -- `$f$ attains its maximum on $D$`, `every continuous function $f\colon D\to\mathbb{R}$ attains its
  -- maximum and its minimum`: a point of `D` where the value is largest (smallest)
  let attains : Option (List Chunk) := do
    let i ← cs.findIdx? fun ch => match ch with | .w w => w == w!"attains" | _ => false
    let used : List Codes := avoid ++ cs.flatMap fun c => match c with
      | .m ts => ts.filterMap fun t => match t with | .id v => some v | _ => none
      | _ => []
    let lows := [w!"c", w!"x", w!"t", w!"s", w!"u", w!"y"].filter (!used.contains ·)
    let c ← lows[0]?
    let x ← lows[1]?
    let ext (r : List Chunk) : Option (Bool × List Chunk) := match r with
      | .w a :: .w m :: r' =>
        if (a == w!"its" || a == w!"a") && (m == w!"maximum" || m == w!"minimum") then some (m == w!"maximum", r') else none
      | _ => none
    let (mx1, r1) ← ext (cs.drop (i + 1))
    let (two, r2) : List Bool × List Chunk := match r1 with
      | .w a :: r => if a == w!"and" then match ext r with
          | some (mx2, r') => ([mx1, mx2], r')
          | none => ([mx1], r1)
        else ([mx1], r1)
      | _ => ([mx1], r1)
    let (onD, r3) : Option (List MTok) × List Chunk := match r2 with
      | .w o :: .m d :: r => if o == w!"on" || o == w!"over" || o == w!"in" then (some d, r) else (none, r2)
      | _ => (none, r2)
    if !isEnd r3 then none
    -- (after binders, `for every compact interval $X$ and every continuous function $Y$ on $X$,
    -- $Y$ attains …`: the domain of the function there)
    let pre : List Chunk := match cs.head? with
      | some (.w fo) =>
        if fo != w!"for" then [] else
        match ((cs.take i).zipIdx.filter fun (c, _) => match c with | .p 44 => true | _ => false).getLast? with
        | some (_, k) => cs.take (k + 1)
        | none => []
      | _ => []
    let subj := (cs.take i).drop pre.length
    let domIn (f : Codes) : Option (List MTok) := (List.range pre.length).findSome? fun k =>
      match (pre[k]? : Option Chunk), (pre[k + 1]? : Option Chunk), (pre[k + 2]? : Option Chunk) with
      | some (.m [.id g]), some (.w o), some (.m d) => if g == f && o == w!"on" then some d else none
      | _, _, _ => none
    let (lead, fn, dom) ← match subj with
      | [.m [.id f]] => (onD <|> domIn f).map fun d => (pre, f, d)
      | [.w t, .m [.id f]] => if t == w!"then" then onD.map fun d => (pre ++ [.w t], f, d) else none
      | .w q :: rest =>
        if ![w!"every", w!"each", w!"any"].contains q then none else
        -- (`every continuous function on $[a,b]$`: a function `f` of that domain)
        let onDom : Option (List Chunk × Codes × List MTok) := match rest.reverse with
          | .m d :: .w o :: words =>
            if o != w!"on" || !plainWords words.reverse || words.isEmpty || used.contains w!"f" then none else
            some (pre ++ [.w w!"for", .w w!"every"] ++ words.reverse ++
              [.m ([.id w!"f", .sym 58] ++ d ++ [.cmd w!"to", .id w!"\\mathbb{R}"]), .p 44], w!"f", onD.getD d)
          | _ => none
        let bySig : Option (List Chunk × Codes × List MTok) := do
          let some (.m sg) := rest.getLast? | none
          let some (.sig (.id f) _ _) := readSig sg | none
          let i' ← sg.findIdx? (· == .sym 58) <|> sg.findIdx? (· == .cmd w!"colon")
          let j ← sg.findIdx? (· == .cmd w!"to")
          let d := (sg.drop (i' + 1)).take (j - i' - 1)
          if !plainWords rest.dropLast then none
          some (pre ++ [.w w!"for", .w w!"every"] ++ rest ++ [.p 44], f, onD.getD d)
        onDom <|> bySig
      | _ => none
    let app (v : Codes) : List MTok := [.id fn, .sym 40, .id v, .sym 41]
    let clause (mx : Bool) : List Chunk :=
      [.w w!"there", .w w!"is", .m ([.id c, .cmd w!"in"] ++ dom), .w w!"such", .w w!"that",
       .m ((if mx then app x else app c) ++ [.cmd w!"le"] ++ (if mx then app c else app x)),
       .w w!"for", .w w!"all", .m ([.id x, .cmd w!"in"] ++ dom)]
    let body := match two with
      | [a, b] => clause a ++ [.p 44, .w w!"and"] ++ clause b
      | _ => clause mx1
    some (lead ++ body ++ [.p 46])
  -- `SUBJ is [either] X or Y`: `SUBJ is X or SUBJ is Y`
  let eitherOrOf (whole cs : List Chunk) : Option (List Chunk) := do
    -- (after the binders of `For every NP $X$, …`)
    let (pre, cs) : List Chunk × List Chunk := match cs with
      | .w f :: _ =>
        if f != w!"for" then ([], cs) else
        match cs.findIdx? (fun ch => match ch with | .p 44 => true | _ => false) with
        | some c => (cs.take (c + 1), cs.drop (c + 1))
        | none => ([], cs)
      | _ => ([], cs)
    let i ← cs.findIdx? fun ch => match ch with | .w w => w == w!"is" | _ => false
    let (front, subj) := lastSubject (cs.take i)
    let pre := pre ++ front
    if subj.isEmpty then none
    let r := cs.drop (i + 1)
    let r := (kw [w!"either"] r).getD r
    let j ← r.findIdx? fun ch => match ch with | .w w => w == w!"or" | _ => false
    let x := r.take j
    let rest := r.drop (j + 1)
    let k ← rest.findIdx? fun ch => match ch with | .p 46 => true | _ => false
    let y := rest.take k
    if x.isEmpty || y.isEmpty || k + 1 != rest.length then none
    if (cs.filter fun ch => match ch with | .w w => w == w!"is" || w == w!"or" | _ => false).length != 2 then none
    -- (`SUBJ is X, Y or Z`: each of them, `SUBJ is X or SUBJ is Y or SUBJ is Z`; not with `and`)
    let xs : List (List Chunk) := (x.foldr (fun ch (acc : List (List Chunk)) => match ch, acc with
      | .p 44, _ => [] :: acc
      | _, cur :: more => (ch :: cur) :: more
      | _, [] => [[ch]]) [[]]).filter (!·.isEmpty)
    if x.any (fun ch => match ch with | .w w => w == w!"and" | _ => false) then none
    -- (`SUBJ is not X or Y` is neither: `not` is of both, and is not left with the first alone)
    if x.any (fun ch => match ch with | .w w => w == w!"not" | _ => false) then none
    -- (`SUBJ is even or odd if and only if …`, `… or odd and …`: a statement joined to another one)
    if hasLink x || hasLink y || y.any (fun ch => match ch with | .w w => w == w!"and" | _ => false) then none
    -- (`every integer $n$ is X or Y`: `for every integer $n$, $n$ is X or $n$ is Y`. The subject twice would say that all of them are X, or all of them are Y)
    let isW (ws : List Codes) (ch : Chunk) : Bool := match ch with | .w w => ws.contains w | _ => false
    let quantifiers : List Codes := [w!"every", w!"each", w!"any", w!"all", w!"some", w!"no", w!"a", w!"an", w!"one", w!"both"]
    let (pre, subj) ← if !subj.any (isW quantifiers) then some (pre, subj) else match subj with
      | .w q :: np =>
        if ![w!"every", w!"each", w!"any"].contains q || np.isEmpty || np.any (isW quantifiers) then none else
        let binder (np : List Chunk) (v : Codes) : List Chunk × List Chunk := (pre ++ [.w w!"for", .w w!"every"] ++ np ++ [.p 44], [.m [.id v]])
        match npFormula np with
        | some (.id v :: _, false) => some (binder np v)
        | some (_, false) => none
        | _ =>
          -- (`every element of $A$`: `every element $X$ of $A$`)
          let k := (np.findIdx? (isW [w!"of", w!"in", w!"on", w!"over", w!"with", w!"without", w!"such", w!"that", w!"which", w!"from", w!"to", w!"between", w!"satisfying",
            w!"containing", w!"dividing", w!"greater", w!"less", w!"larger", w!"smaller", w!"at", w!"not", w!"divisible", w!"different", w!"equal", w!"coprime"])).getD np.length
          let v := nestVar avoid whole
          if k == 0 then none else some (binder (np.take k ++ [.m [.id v]] ++ np.drop k) v)
      | _ => none
    -- (`SUBJ is less than $a$ or $b$`: `less than` is said of `b` too. `SUBJ is even or $b>1$`: two statements)
    let items ← (xs ++ [y]).foldlM (fun (acc : List (List Chunk)) (it : List Chunk) => match it, acc.getLast? with
      | .m b :: more, some prev =>
        -- (`If SUBJ is less than $a$ or $b$, then …`: the last item goes up to the final point)
        if !(match more with | [] | .p 44 :: _ => true | _ => false) then some (acc ++ [it]) else
        if (match readFormula b with | some (.chain ..) => true | _ => false) then none else
        match prev.reverse with
        | .m _ :: w :: ws => some (acc ++ [(w :: ws).reverse ++ it])
        | _ => some (acc ++ [it])
      | _, _ => some (acc ++ [it])) []
    let alts := items.map fun it => subj ++ [Chunk.w w!"is"] ++ it
    some (pre ++ (alts.intersperse [Chunk.w w!"or"]).flatten ++ [.p 46])
  -- (`If $n$ is a multiple of $m$ or $3$, then $n^2$ is a multiple of $m$.`: the condition alone. `Suppose that $a$ is less than $b$ or $c$.`)
  let eitherOr : Option (List Chunk) := match cs with
    | .w f :: rest =>
      if f == w!"if" then
        eitherOrOf cs cs <|> do
          let k ← (List.range cs.length).find? fun (k : Nat) => match cs[k]?, cs[k + 1]? with
            | some (Chunk.p 44), some (Chunk.w t) => t == w!"then"
            | _, _ => false
          (eitherOrOf cs (cs.take k ++ [.p 46])).map fun r => r.dropLast ++ cs.drop k
      else if f == w!"suppose" || f == w!"assume" then match rest with
        | .w t :: more => if t == w!"that" then (eitherOrOf cs more).map ([.w f, .w t] ++ ·) else eitherOrOf cs cs
        | _ => eitherOrOf cs cs
      else eitherOrOf cs cs
    | _ => eitherOrOf cs cs
  -- `SUBJ is neither X nor Y`: `SUBJ is not X and SUBJ is not Y`
  let neitherNor : Option (List Chunk) := do
    let (pre, cs) : List Chunk × List Chunk := match cs with
      | .w f :: _ =>
        if f != w!"for" then ([], cs) else
        match cs.findIdx? (fun ch => match ch with | .p 44 => true | _ => false) with
        | some c => (cs.take (c + 1), cs.drop (c + 1))
        | none => ([], cs)
      | _ => ([], cs)
    let i ← cs.findIdx? fun ch => match ch with | .w w => w == w!"is" || w == w!"are" | _ => false
    let (front, subj) := lastSubject (cs.take i)
    -- (`$n>3$ or $n$ is neither even nor prime`: `and` would join the first two)
    if front.any fun ch => match ch with | .w w => w == w!"or" | _ => false then none
    let pre := pre ++ front
    let verb := cs[i]?.getD (.w w!"is")
    if subj.isEmpty then none
    let r ← kw [w!"neither"] (cs.drop (i + 1))
    let j ← r.findIdx? fun ch => match ch with | .w w => w == w!"nor" | _ => false
    let x := r.take j
    let rest := r.drop (j + 1)
    let k ← rest.findIdx? fun ch => match ch with | .p 46 => true | _ => false
    let y := rest.take k
    if x.isEmpty || y.isEmpty || k + 1 != rest.length then none
    -- (`SUBJ is neither even nor odd if and only if …`, `… and …`: a statement joined to another one)
    if hasLink x || hasLink y || y.any (fun ch => match ch with | .w w => w == w!"and" || w == w!"or" | _ => false) then none
    -- (`neither less than $a$ nor $b$`: `less than` is said of `b` too)
    let y : List Chunk := match x.reverse, y with
      | .m _ :: ws, [.m b] => if ws.isEmpty then y else ws.reverse ++ [.m b]
      | _, _ => y
    -- (`Let $n$ be an integer that is neither even nor prime.`: `that is not even and not prime`)
    let again : List Chunk := match subj.getLast? with
      | some (.w w) => if w == w!"that" || w == w!"which" then [] else subj ++ [verb]
      | _ => subj ++ [verb]
    some (pre ++ subj ++ [verb, .w w!"not"] ++ x ++ [.w w!"and"] ++ again ++ [.w w!"not"] ++ y ++ [.p 46])
  -- `The number $\sqrt2$ is irrational.`, `The polynomial $x^2-2$ is …`: what the noun says of the
  -- formula, and the claim (`$\sqrt2$ is a number and $\sqrt2$ is irrational`)
  let appositive : Option (List Chunk) := do
    let .w t :: rest := cs | none
    if t != w!"the" then none
    let ws := rest.takeWhile fun ch => match ch with | .w w => !nestStops.contains w | .p 45 => true | _ => false
    if ws.isEmpty then none
    let .m f :: after := rest.drop ws.length | none
    -- (not a letter: `the group $G$` is read on its own)
    if (match f with | [.id _] => true | _ => false) then none
    let .w v :: _ := after | none
    if ![w!"is", w!"are", w!"has", w!"divides", w!"converges", w!"diverges", w!"satisfies"].contains v then none
    let trivial := [[w!"number"], [w!"real", w!"number"]].contains (plain ws)
    if trivial then some ([.m f] ++ after)
    else some ([.m f, .w w!"is", .w (if (match (plain ws).head? >>= List.head? with
        | some ch => [97, 101, 105, 111, 117].contains ch | none => false) then w!"an" else w!"a")] ++ ws ++ [.w w!"and", .m f] ++ after)
  -- `In a principal ideal domain, every irreducible element is prime.`: `For every principal ideal
  -- domain $X$, every irreducible element of $X$ is prime.`
  let inA : Option (List Chunk) := do
    let .w i :: a :: r := cs | none
    if i != w!"in" || !isIndef a then none
    let np := r.takeWhile fun ch => match ch with | .w w => !nestStops.contains w | .p 45 => true | _ => false
    if np.isEmpty then none
    let (x, r1) := match r.drop np.length with
      | .m [.id v] :: r' => (v, r')
      | r' => (fresh 0, r')
    let r2 ← punct 44 r1
    let .w q :: r3 := r2 | none
    if ![w!"every", w!"each", w!"any", w!"all"].contains q then none
    let np1 := r3.takeWhile fun ch => match ch with | .w w => !nestStops.contains w | .p 45 => true | _ => false
    if np1.isEmpty then none
    let after := r3.drop np1.length
    let comp : List Chunk := match after with
      | .w p :: _ => if [w!"of", w!"in", w!"over"].contains p then [] else [.w w!"of", .m [.id x]]
      | _ => [.w w!"of", .m [.id x]]
    some ([.w w!"for", .w w!"every"] ++ np ++ [.m [.id x], .p 44, .w q] ++ np1 ++ comp ++ after)
  -- `Let $T$ be a linear operator between normed spaces.`: `Let $X$ be a normed space, let $Y$
  -- be a normed space and let $T\colon X\to Y$ be a linear operator.`
  let between : Option (List Chunk) := do
    let r ← kw [w!"let"] cs
    let .m [.id v] :: .w be :: .w det :: r1 := r | none
    if be != w!"be" || !isIndef (.w det) then none
    let i ← r1.findIdx? fun ch => match ch with | .w w => w == w!"between" | _ => false
    let front := r1.take i
    if !plainWords front then none
    let (np2, after) := nestNP (r1.length + 1) [] (r1.drop (i + 1))
    let .w last := (← np2.getLast?) | none
    let one := np2.dropLast ++ [.w ((DefForm.singular last).getD last)]
    let x := fresh 0
    let y := fresh 1
    some ([.w w!"let", .m [.id x], .w w!"be", .w w!"a"] ++ one ++ [.p 44, .w w!"let", .m [.id y], .w w!"be", .w w!"a"] ++ one ++
      [.w w!"and", .w w!"let", sig v x y, .w w!"be", .w det] ++ front ++ after)
  -- `Every subgroup of index $2$ is normal.`: of every group, `For every group $X$, every subgroup
  -- of $X$ of index $2$ in $X$ is normal.`
  let ofIndex : Option (List Chunk) := do
    let .w q :: rest := cs | none
    if ![w!"every", w!"each", w!"any"].contains q then none
    let i ← rest.findIdx? fun ch => match ch with | .w w => w == w!"of" | _ => false
    let front := rest.take i
    if !(plain front == [w!"subgroup"] || plain front == [w!"normal", w!"subgroup"]) then none
    let .w ix :: .m n :: after := rest.drop (i + 1) | none
    if ix != w!"index" then none
    let x := fresh 0
    let h := fresh 1
    some ([.w w!"for", .w w!"every", .w w!"group", .m [.id x], .w w!"and", .w w!"every"] ++ front ++
      [.m [.id h], .w w!"of", .m [.id x], .w w!"of", .w w!"index", .m n, .w w!"in", .m [.id x], .p 44, .m [.id h]] ++ after)
  -- `Let $G$ be a finite $p$-group.`, with a new letter `p`: `Let $p$ be a prime and let $G$ be …`
  let pGroup : Option (List Chunk) := do
    let i ← (List.range cs.length).find? fun i => match (cs[i]? : Option Chunk), (cs[i + 1]? : Option Chunk), (cs[i + 2]? : Option Chunk) with
      | some (.m [.id _]), some (.p 45), some (.w g) => g == w!"group" || g == w!"groups" || g == w!"subgroup" || g == w!"subgroups"
      | _, _, _ => false
    let .m [.id p] := (← cs[i]?) | none
    let before : List Codes := (cs.take i).flatMap fun ch => match ch with
      | .m ts => ts.filterMap fun t => match t with | .id v => some v | _ => none
      | _ => []
    if avoid.contains p || before.contains p then none
    let .w l :: _ := cs | none
    if l == w!"let" then some ([.w w!"let", .m [.id p], .w w!"be", .w w!"a", .w w!"prime", .w w!"and"] ++ cs)
    else if [w!"every", w!"each", w!"any"].contains l then some ([.w w!"for", .w w!"every", .w w!"prime", .m [.id p], .p 44] ++ cs)
    else none
  image <|> two <|> forEvery <|> quant <|> theOf <|> sigLet <|> letB <|> whereB <|> whereMid <|> dividing <|> attains <|> inA <|>
    between <|> ofIndex <|> pGroup <|> genericB <|> appositive <|> eitherOr <|> neitherNor

/-- The wordings that the lexer replaces, in a sentence made from another (whose words were
replaced before it was made): `$Y$ converges.` is `$Y$ is convergent.` -/
def chunkForms : Nat → List Chunk → List Chunk
  | 0, cs => cs
  -- (`… sequence of real numbers converges if and only if it is …`: a noun as the subject)
  | f + 1, .w n :: .w v :: rest =>
    let ends := match rest with
      | [] | .p _ :: _ => true
      | .w w :: _ => [w!"and", w!"or", w!"if", w!"iff", w!"whenever", w!"since", w!"but"].contains w
      | _ => false
    if (v == w!"converges" || v == w!"diverges") && ends && ![w!"not", w!"does", w!"which", w!"that", w!"and", w!"or"].contains n then
      .w n :: .w w!"is" :: .w (if v == w!"converges" then w!"convergent" else w!"divergent") :: chunkForms f rest
    else .w n :: chunkForms f (.w v :: rest)
  | f + 1, .m x :: .w v :: rest =>
    let ends := match rest with
      | [] | .p _ :: _ => true
      | .w w :: _ => [w!"and", w!"or", w!"if", w!"iff", w!"whenever", w!"since", w!"but"].contains w
      | _ => false
    if (v == w!"converges" || v == w!"diverges") && ends then
      .m x :: .w w!"is" :: .w (if v == w!"converges" then w!"convergent" else w!"divergent") :: chunkForms f rest
    -- (`$X$ has even degree`: `$X$ is of even degree`)
    else if v == w!"has" && (
        let qs := [w!"order", w!"characteristic", w!"dimension", w!"index", w!"degree"]
        (match rest with
          | .w a :: .w q :: _ => [w!"finite", w!"infinite", w!"prime", w!"odd", w!"even", w!"positive"].contains a && qs.contains q
          | _ => false) ||
        (match rest with
          | .w q :: .m _ :: _ => qs.contains q
          | _ => false) ||
        (match rest with
          | .w q :: .w a :: .w b :: .m _ :: _ => qs.contains q && a == w!"at" && (b == w!"most" || b == w!"least")
          | _ => false)) then
      .m x :: .w w!"is" :: .w w!"of" :: chunkForms f rest
    else .m x :: chunkForms f (.w v :: rest)
  | f + 1, c :: rest => c :: chunkForms f rest
  | _, [] => []

/-- Words before `even` where it is an adjective: `is even if`, `is positive and even if`. After another word, `$n$ is positive even if $k<0$`, it is the
adverb of `even if`. -/
def beforeEven : List Codes := [w!"is", w!"are", w!"be", w!"both", w!"also", w!"all", w!"again", w!"not", w!"neither", w!"nor", w!"and", w!"or",
  w!"either", w!"then", w!"always", w!"necessarily", w!"an", w!"indeed", w!"clearly", w!"thus", w!"hence", w!"therefore", w!"remains", w!"stays"]

/-- `$X$ is cyclic if the order of $X$ is squarefree.` (in a result): `If the order of $X$ is
squarefree, then $X$ is cyclic.`, after the binders of `For every NP $X$, …`. Not with `only
if`, `even if`, `if and only if` or a `then` of its own. -/
def postIf (cs : List Chunk) : Option (List Chunk) := do
  if cs.any (fun c => match c with | .w w => w == w!"then" || w == w!"iff" | _ => false) then none
  let ifs := cs.zipIdx.filter fun (c, i) => match c with
    | .w w => w == w!"if" && i > 0
    | _ => false
  let [(_, k)] := ifs | none
  -- (`even if`; `$n$ is even if …` is about `even`)
  if (match (cs[k - 2]? : Option Chunk), (cs[k - 1]? : Option Chunk), (cs[k + 1]? : Option Chunk) with
      | before, some (.w a), after =>
        a == w!"only" || (a == w!"even" && !(match before with | some (.w b) => beforeEven.contains b | _ => false)) || (match after with | some (.w b) => b == w!"and" | _ => false)
      | _, _, some (.w b) => b == w!"and"
      | _, _, _ => false) then none
  -- (the binders before the claim, `For every NP $X$,`)
  let pre : List Chunk := match cs with
    | .w f :: .w q :: _ =>
      if f == w!"for" && [w!"every", w!"all", w!"each", w!"any"].contains q then
        match (cs.take k).findIdx? (fun c => match c with | .p 44 => true | _ => false) with
        | some j => cs.take (j + 1)
        | none => []
      else []
    | _ => []
  let main := (cs.take k).drop pre.length
  let cond := cs.drop (k + 1)
  let (cond, stop) := match cond.getLast? with
    | some (.p 46) => (cond.dropLast, [Chunk.p 46])
    | _ => (cond, [])
  if main.isEmpty || cond.isEmpty then none
  if main.any (fun c => match c with | .p 44 => true | _ => false) then none
  some (pre ++ [.w w!"if"] ++ cond ++ [.p 44, .w w!"then"] ++ main ++ stop)

/-- `Let $B$ be the set of all $x\in A$ such that CLAUSE.` (`with`, `for which`, `satisfying`),
where the condition is no formula: a subset `B` of `A` whose elements are the elements of `A`
with the clause. A reading of a sentence, or of a part of one (`… and let $B$ be …`), whose
own reading does not compile. -/
def setSuchOf (cs : List Chunk) : List Sent := Id.run do
  let .w l :: .m bts :: .w be :: .w the :: rest := cs | return []
  if lower l != w!"let" || !(be == w!"be" || be == w!"denote") || the != w!"the" then return []
  let some r := kw [w!"set", w!"of"] rest <|> kw [w!"class", w!"of"] rest | return []
  let r := (kw [w!"all"] r).getD r
  let .m ts :: r1 := r | return []
  let some ([x], d) := binderMath ts | return []
  let .id _ :: .cmd mem :: ats := ts | return []
  if mem != w!"in" || ats.isEmpty then return []
  let some bm := readFormula bts | return []
  let some r2 := kw [w!"such", w!"that"] r1 <|> kw [w!"with"] r1 <|> kw [w!"for", w!"which"] r1 <|> kw [w!"satisfying"] r1
    | return []
  let some (cl, r3) := suchThatClauses (fun r => thereIs r <|> clause r) r2 | return []
  if !isEnd r3 then return []
  return [Sent.letSuchThatNP [.w w!"subset", .w w!"of", .m ats, .m bts]
    (Clause.under (.every [x] d) (.iffC (.fact (.chain (.id x) [(.mem, bm)])) cl))]

/-- `setSuchOf` of a sentence that is not in a proof. -/
def setSuchAlt (s : Sentence) : List Sent :=
  if s.ctx.kind == .proof then [] else
  match chunks (s.toks.length + 1) s.toks [] with
  | some cs => setSuchOf cs
  | none => []

/-- The readings of `nestedIndef`, one step after another (the last first), as readings of
the sentence where its own reading does not compile. -/
def nestedAlts (avoid : List Codes) (s : Sentence) (verbs : List (List Codes) := []) : List Sent := Id.run do
  if s.ctx.kind == .proof then return []
  let some cs := chunks (s.toks.length + 1) s.toks [] | return []
  let generic := match s.ctx.kind with
    | .result e => e.take 3 != w!"def"
    | _ => false
  -- (`Then …`: the rest, after `then`)
  let (lead, cs) : List Chunk × List Chunk := match cs with
    | .w t :: rest => if t == w!"then" then ([.w t], rest) else ([], cs)
    | _ => ([], cs)
  -- (`every NP is … if and only if …` with nothing about the object after the link: each of these forms puts the quantifier in front)
  if subjectBeforeLink cs then return []
  let mut cur := cs
  let mut out : List Sent := []
  let mut nested : List (List Chunk) := []
  for _ in [0:5] do
    match nestedIndef avoid generic cur with
    | some cs' =>
      cur := cs'
      nested := nested ++ [cs']
      if let some sn := sentence (lead ++ cs') <|> sentence (lead ++ chunkForms (cs'.length + 1) cs') <|>
          ((postIf cs').bind fun c => sentence (lead ++ c)) then out := sn :: out
    | none => break
  -- `The set of nilpotent elements of $R$ is an ideal of $R$.`: the set, bound as `Let $X$ be the
  -- set of …` binds it, and the claim about it
  let theSet : Option Sent := do
    let .w t :: .w st :: .w o :: rest := cs | none
    if t != w!"the" || !(st == w!"set" || st == w!"class") || o != w!"of" then none
    let i ← rest.findIdx? fun ch => match ch with | .w w => w == w!"is" || w == w!"are" | _ => false
    let members := rest.take i
    if members.isEmpty || members.any (fun ch => match ch with | .p _ => true | _ => false) then none
    let x := nestVar avoid cs 0
    let .claims tp bs cls ← sentence (lead ++ .m [.id x] :: rest.drop i) | none
    some (.claims tp (.noun ([.w w!"@the", .w st, .w o] ++ members ++ [.m [.id x]]) :: bs) cls)
  -- `In every graph, the number of vertices of odd degree is even.`: the notion of the object
  -- that `in every NOUN` speaks of, as `For every graph $X$, the number of vertices of odd degree
  -- in $X$ is even.` (also `of $X$`)
  let inEvery : List Sent := Id.run do
    let .w i :: .w e :: rest := cs | return []
    if i != w!"in" || !(e == w!"every" || e == w!"any" || e == w!"each") then return []
    let some k := rest.findIdx? (fun c => match c with | .p 44 => true | _ => false) | return []
    let noun := rest.take k
    if noun.isEmpty || !(noun.all fun c => match c with | .w _ | .p 45 => true | _ => false) then return []
    let .w t :: body := rest.drop (k + 1) | return []
    if t != w!"the" then return []
    let verbs := [w!"is", w!"are", w!"has", w!"have", w!"divides", w!"equals", w!"contains"]
    let some j := body.findIdx? (fun c => match c with | .w w => verbs.contains w | _ => false) | return []
    let words := body.take j
    if words.isEmpty || !(words.all fun c => match c with | .w _ | .p 45 => true | _ => false) then return []
    let x := nestVar avoid cs 2
    -- (a notion after the verb, `is the number of vertices minus $1$`, of the same object)
    let ops := [w!"plus", w!"minus", w!"times"]
    let rec obj (prep : Codes) : Nat → List Chunk → List Chunk
      | 0, cs => cs
      | f + 1, cs => match cs with
        | .w t :: more =>
          if t != w!"the" then .w t :: obj prep f more else
          let ws := more.takeWhile fun c => match c with | .w w => !ops.contains w | .p 45 => true | _ => false
          match more.drop ws.length with
          | [] | .p _ :: _ | .w _ :: _ =>
            if ws.isEmpty then .w t :: obj prep f more
            else .w t :: ws ++ [.w prep, .m [.id x]] ++ obj prep f (more.drop ws.length)
          | c :: rest => .w t :: ws ++ c :: obj prep f rest
        | c :: more => c :: obj prep f more
        | [] => []
    let mut acc : List Sent := []
    for prep in [w!"in", w!"of"] do
      let after := body.drop j
      for tail in [after, (body.take (j + 1)).drop j ++ obj prep (after.length + 1) (after.drop 1)] do
        if let some sn := sentence (lead ++ [.w w!"for", .w w!"every"] ++ noun ++ [.m [.id x], .p 44, .w w!"the"] ++ words ++
            [.w prep, .m [.id x]] ++ tail) then acc := acc ++ [sn]
    return acc
  -- `The complete graph on $n$ vertices has $n(n-1)/2$ edges.`: the value of a notion with its
  -- arguments, bound as `Let $X$ be the complete graph on $n$ vertices.` binds it, and the claim
  -- about it (a notion of the vocabulary: the elaboration looks it up)
  let theNotion : Option Sent := do
    let .w t :: rest := cs | none
    if t != w!"the" then none
    let verbs := [w!"is", w!"are", w!"has", w!"have", w!"contains", w!"divides", w!"equals", w!"lies", w!"satisfies"]
    let i ← rest.findIdx? fun ch => match ch with | .w w => verbs.contains w | _ => false
    let phrase := rest.take i
    if phrase.isEmpty || phrase.any (fun ch => match ch with | .p p => p != 45 | .w w => w == w!"the" || w == w!"a" || w == w!"an" | _ => false) then none
    if !(phrase.any fun ch => match ch with | .m _ => true | _ => false) then none
    if !(match phrase.head? with | some (.w _) => true | _ => false) then none
    let x := nestVar avoid cs 1
    let .claims tp bs cls ← sentence (lead ++ .m [.id x] :: rest.drop i) | none
    some (.claims tp (.noun ([.w w!"@the"] ++ phrase ++ [.m [.id x]]) :: bs) cls)
  -- `$X$ and $Y$ are isomorphic`: `$X$ is isomorphic to $Y$` (also `with`, `from`), the
  -- relation of the two said of one of them about the other
  let single (ts : List MTok) : Bool := match readFormula ts with | some (.id _) => true | _ => false
  let stops := [w!"then", w!"and", w!"or", w!"if", w!"iff", w!"for", w!"since", w!"so", w!"but", w!"to", w!"with",
    w!"from", w!"in", w!"of", w!"on", w!"as", w!"than", w!"by", w!"at", w!"distinct", w!"equal", w!"disjoint",
    w!"orthogonal", w!"coprime", w!"independent", w!"pairwise", w!"mutually", w!"both", w!"not"]
  let rec pairForm (prep : Codes) : Nat → List Chunk → Option (List Chunk)
    | 0, _ => none
    | f + 1, cs =>
      match cs with
      | .m x :: .w a :: .m y :: .w are :: rest =>
        let ws := rest.takeWhile fun c => match c with
          | .w w => !stops.contains w
          | .p 45 => true
          | _ => false
        let after := rest.drop ws.length
        let ends := match after with
          | [] | .p _ :: _ => true
          | .w w :: _ => [w!"then", w!"and", w!"or", w!"if", w!"iff", w!"since", w!"so", w!"but"].contains w
          | _ => false
        if a == w!"and" && are == w!"are" && single x && single y && !ws.isEmpty && ends then
          some ([.m x, .w w!"is"] ++ ws ++ [.w prep, .m y] ++ ((pairForm prep f after).getD after))
        else (pairForm prep f (.w a :: .m y :: .w are :: rest)).map (.m x :: ·)
      | c :: rest => (pairForm prep f rest).map (c :: ·)
      | [] => none
  -- (`Moreover, $G$ and $H$ are isomorphic if $G=H$.` in a theorem names nothing, `namesNothing`: a claim, as behind `Then`)
  let pairs : List Sent := [w!"to", w!"with", w!"from"].filterMap fun prep => do
    let cs' ← pairForm prep (cs.length + 1) cs
    let sn ← sentence (lead ++ cs')
    if namesNothing s.ctx.kind cs sn then (sentence (.w w!"then" :: (marker cs').2)).filter (!namesNothing s.ctx.kind cs ·) else some sn
  -- `$A$ and $B$ have the same characteristic polynomial`: `the characteristic polynomial of
  -- $A$ equals the characteristic polynomial of $B$`
  let rec sameForm : Nat → List Chunk → Option (List Chunk)
    | 0, _ => none
    | f + 1, cs =>
      match cs with
      | .m x :: .w a :: .m y :: .w h :: .w t :: .w sm :: rest =>
        let ws := rest.takeWhile fun c => match c with
          | .w w => !stops.contains w
          | .p 45 => true
          | _ => false
        let after := rest.drop ws.length
        -- (two terms, `$A$ and $A^T$`)
        let termLike (ts : List MTok) : Bool := match readFormula ts with
          | some (.chain _ _) | some (.conj _) | some (.tuple _) | none => false
          | _ => true
        if a == w!"and" && h == w!"have" && t == w!"the" && sm == w!"same" && termLike x && termLike y && !ws.isEmpty then
          some ([.w w!"the"] ++ ws ++ [.w w!"of", .m x, .w w!"equals", .w w!"the"] ++ ws ++ [.w w!"of", .m y] ++ after)
        else (sameForm f (.w a :: .m y :: .w h :: .w t :: .w sm :: rest)).map (.m x :: ·)
      | c :: rest => (sameForm f rest).map (c :: ·)
      | [] => none
  -- (alone, and after the pairs of the same sentence: `if $A$ and $B$ are similar, then $A$ and
  -- $B$ have the same …`)
  let same : List Sent := ((cs :: [w!"to", w!"with", w!"from"].filterMap fun prep => pairForm prep (cs.length + 1) cs).filterMap fun c =>
    (sameForm (c.length + 1) c).bind fun cs' => sentence (lead ++ cs'))
  -- `Let $A$ and $B$ be similar matrices`: the matrix `A`, and a matrix `B` similar to `A` (also
  -- `with`, `from`)
  let letPair : List Sent := match cs with
    | .w l :: .m x :: .w a :: .m y :: .w be :: .w adj :: rest@(.w _ :: _) =>
      if lower l != w!"let" || a != w!"and" || be != w!"be" || !single x || !single y || stops.contains adj then [] else
      let np := rest.takeWhile fun c => match c with | .w w => !stops.contains w | .p 45 => true | _ => false
      let after := rest.drop np.length
      if np.isEmpty || !(match after with | [] | [.p 46] => true | _ => false) then [] else
      -- (`consecutive`, where the article defines it: of `$a$` and `$b$` in this order)
      let (x, y) := if (w!"consecutive").isSuffixOf adj then (y, x) else (x, y)
      -- (the first object, then the second with the relation to it: `matrices $B$ similar to $A$`)
      [w!"to", w!"with", w!"from"].map fun prep =>
        Sent.assumeAll [.noun (np ++ [.m x]), .noun (np ++ [.m y, .w adj, .w prep, .m x])] []
    | _ => []
  -- `Similar matrices have the same characteristic polynomial.`: for every matrix `X` and every
  -- matrix `Y` similar to `X`, the characteristic polynomial of `X` equals that of `Y`
  let genericSame : List Sent := match cs with
    | .w adj :: rest =>
      if !generic || stops.contains (lower adj) then [] else
      let np := rest.takeWhile fun c => match c with | .w w => w != w!"have" && !stops.contains w | .p 45 => true | _ => false
      match rest.drop np.length with
      | .w h :: .w t :: .w sm :: rest2 =>
        if np.isEmpty || h != w!"have" || t != w!"the" || sm != w!"same" then [] else
        let ws := rest2.takeWhile fun c => match c with | .w w => !stops.contains w | .p 45 => true | _ => false
        let after := rest2.drop ws.length
        if ws.isEmpty || !(match after with | [] | [.p 46] => true | _ => false) then [] else
        let x := nestVar avoid cs 0
        let y := nestVar avoid cs 1
        let claim := [.w w!"the"] ++ ws ++ [.w w!"of", .m [.id x], .w w!"equals", .w w!"the"] ++ ws ++ [.w w!"of", .m [.id y]] ++ after
        [w!"to", w!"with", w!"from"].filterMap fun prep => do
          let .claims tp bs cls ← sentence claim | none
          some (.claims tp ([.noun (np ++ [.m [.id x]]), .noun (np ++ [.m [.id y], .w (lower adj), .w prep, .m [.id x]])] ++ bs) cls)
      | _ => []
    | _ => []
  -- `Any two bases of $V$ have the same number of elements.`: for every two objects of the
  -- noun, the notion of one equals that of the other
  let anyTwoAt (lead cs : List Chunk) : List Sent :=
    -- (`Two consecutive integers are coprime.`, in a result: any two)
    let cs : List Chunk := match cs with
      | .w t :: _ => if generic && lower t == w!"two" then Chunk.w w!"any" :: Chunk.w w!"two" :: cs.drop 1 else cs
      | _ => cs
    match cs with
    | .w a :: .w t :: rest =>
      if lower a != w!"any" || t != w!"two" then [] else
      let np0 := rest.takeWhile fun c => match c with | .w w => w != w!"have" && w != w!"are" | .m _ => true | .p 45 => true | _ => false
      let x := nestVar avoid cs 0
      let y := nestVar avoid cs 1
      -- the claims about `x` and `y`: `the WORDS of $x$ equals the WORDS of $y$`, or `$x$ is WORDS
      -- to (with, from) $y$`
      let claims : List (List Chunk) := match rest.drop np0.length with
        | .w h :: .w th :: .w sm :: rest2 =>
          if h != w!"have" || th != w!"the" || sm != w!"same" then [] else
          -- (`the same number of elements`: words, `of` included)
          let ws := rest2.takeWhile fun c => match c with | .w w => w == w!"of" || !stops.contains w | .p 45 => true | _ => false
          let after := rest2.drop ws.length
          if ws.isEmpty || !(match after with | [] | [.p 46] => true | _ => false) then [] else
          [[.w w!"the"] ++ ws ++ [.w w!"of", .m [.id x], .w w!"equals", .w w!"the"] ++ ws ++ [.w w!"of", .m [.id y]] ++ after]
        | .w are :: rest2 =>
          if are != w!"are" then [] else
          let ws := rest2.takeWhile fun c => match c with | .w w => !stops.contains w | .p 45 => true | _ => false
          let after := rest2.drop ws.length
          -- (`Any two distinct primes are coprime.`: of the two together)
          let wsAll := rest2.takeWhile fun c => match c with | .w _ | .p 45 => true | _ => false
          let together : List (List Chunk) :=
            if wsAll.isEmpty || !(match rest2.drop wsAll.length with | [] | [.p 46] => true | _ => false) then [] else
            [[.m [.id x], .w w!"and", .m [.id y], .w w!"are"] ++ rest2]
          if ws.isEmpty || !(match after with | [] | [.p 46] => true | _ => false) then together else
          ([w!"to", w!"with", w!"from"].map fun prep => [.m [.id x], .w w!"is"] ++ ws ++ [.w prep, .m [.id y]] ++ after) ++ together
        | _ => []
      if np0.isEmpty then [] else
      -- (`of a finite-dimensional vector space`: one space for both, bound before them)
      let art := np0.findIdx? fun c => match c with | .w w => w == w!"a" || w == w!"an" | _ => false
      let (pre, np) : List Chunk × List Chunk := match art with
        | some k =>
          if k == 0 || (match np0[k - 1]? with | some (.w o) => o != w!"of" | _ => true) then ([], []) else
          let z := nestVar avoid cs 2
          ([.w w!"for", .w w!"every"] ++ np0.drop (k + 1) ++ [.m [.id z], .p 44], np0.take k ++ [.m [.id z]])
        | none => ([], np0)
      -- (`two distinct primes`, `two consecutive integers`: a condition on both)
      let (np, ps) := collectiveWords 8 np
      let together : List Bind := if ps.isEmpty then [] else
        ((collectiveCond ps [[.id x], [.id y]] np).map Bind.ifCond).toList
      if !ps.isEmpty && together.isEmpty then [] else
      if np.isEmpty then [] else
      -- (the variable after the noun phrase, as `Let $B$ be bases of $V$` has it)
      let withVar (v : Codes) : List Chunk := np ++ [.m [.id v]]
      -- (also each object of the noun in the singular, `every basis $X$ of $Z$`: the
      -- plural's last word, by the rules of English plurals)
      let head := (np.findIdx? fun c => match c with | .w w => w == w!"of" | _ => false).getD np.length
      let sings : List (List Chunk) := match np[head - 1]? with
        | some (.w w) =>
          let ends (e : Codes) : Bool := w.length > e.length && w.drop (w.length - e.length) == e
          let stem (k : Nat) : Codes := w.take (w.length - k)
          let cands : List Codes :=
            (if ends w!"ices" then [stem 4 ++ w!"ex", stem 4 ++ w!"ix"] else []) ++
            (if ends w!"ses" then [stem 3 ++ w!"sis"] else []) ++
            (if ends w!"ies" then [stem 3 ++ w!"y"] else []) ++
            (if ends w!"es" then [stem 2] else []) ++
            (if ends w!"s" then [stem 1] else [])
          cands.map fun sg => (np.take (head - 1) ++ [.w sg]) ++ np.drop head
        | _ => []
      let atVar (n : List Chunk) (v : Codes) : List Chunk :=
        let ws0 := n.takeWhile fun c => match c with | .w w => w != w!"of" | .p 45 => true | .m _ => true | _ => false
        ws0 ++ [.m [.id v]] ++ n.drop ws0.length
      claims.flatMap fun claim =>
        match sentence (lead ++ pre ++ claim) with
        | some (.claims tp bs cls) =>
          -- (one binder list, each object after the ones it refers to)
          let flat := bs.flatMap fun b => match b with | .many bs' => bs' | b => [b]
          let mk (x' y' : List Chunk) : Sent :=
            let nouns := [Bind.noun x', Bind.noun y'] ++ together
            .claims tp (if flat.isEmpty && together.isEmpty then nouns else [.many (flat ++ nouns)]) cls
          (sings.map fun n => mk (atVar n x) (atVar n y)) ++ [mk (withVar x) (withVar y)]
        | _ => []
    | _ => []
  -- `$U\cap W$ and $U+W$ are subspaces of $V$`, `$a^2$ and $b^2$ are nonnegative`: each of the
  -- two is (a) … (not a relation of the two: `distinct`, `isomorphic`, …)
  let bothIs : List Sent := match cs with
    | .m x :: .w a :: .m y :: .w are :: rest =>
      if a != w!"and" || are != w!"are" then [] else
      let pred := match rest.getLast? with | some (.p 46) => rest.dropLast | _ => rest
      let (definite, pred) : Bool × List Chunk := match kw [w!"the"] pred with | some r => (true, r) | none => (false, pred)
      -- (`are not the primes less than $5$`: which part of it is denied, the words do not say)
      if (kw [w!"not", w!"the"] pred).isSome || (definite && leavesOpen pred) then [] else
      let relational := [w!"isomorphic", w!"homeomorphic", w!"conjugate", w!"similar", w!"congruent", w!"equivalent",
        w!"parallel", w!"perpendicular", w!"adjacent", w!"comparable", w!"equinumerous", w!"related", w!"orthogonal",
        w!"distinct", w!"equal", w!"disjoint", w!"coprime", w!"independent", w!"pairwise", w!"mutually", w!"both",
        w!"different", w!"identical", w!"opposite", w!"complementary", w!"dual", w!"inverse", w!"inverses", w!"permutable"]
      -- (one statement: no link, and no statement of its own after `and` or `or`)
      let joined := hasLink pred || (List.range pred.length).any fun i => match pred.drop i with
        | .w j :: r => (j == w!"and" || j == w!"or") && ownStatement r
        | _ => false
      -- (`$a$ and $b$ are less than $k$ for some integer $k$`: one `k` for both of them)
      let shared : Bool := (List.range pred.length).any fun i => saysThereIs (pred.drop i)
      if pred.isEmpty || joined || shared || pred.any (fun c => match c with | .w w => relational.contains (lower w) | .p p => p != 45 | _ => false) then [] else
      let mk (p : List Chunk) : List Chunk := [.m x, .w w!"is"] ++ p ++ [.w w!"and", .m y, .w w!"is"] ++ p ++ [.p 46]
      -- (a plural noun: its head word in the singular, after an article)
      let head := (pred.findIdx? fun c => match c with | .w w => w == w!"of" || w == w!"in" || w == w!"with" | .m _ => true | _ => false).getD pred.length
      let singularAt (i : Nat) : List (List Chunk) := match (pred[i]? : Option Chunk) with
        | some (Chunk.w w) =>
          let ends (e : Codes) : Bool := w.length > e.length && w.drop (w.length - e.length) == e
          let stem (k : Nat) : Codes := w.take (w.length - k)
          let cands : List Codes :=
            (if ends w!"ices" then [stem 4 ++ w!"ex", stem 4 ++ w!"ix"] else []) ++
            (if ends w!"ses" then [stem 3 ++ w!"sis"] else []) ++
            (if ends w!"ies" then [stem 3 ++ w!"y"] else []) ++
            (if ends w!"es" then [stem 2] else []) ++
            (if ends w!"s" then [stem 1] else [])
          cands.map fun sg =>
            let p := pred.take i ++ [Chunk.w sg] ++ pred.drop (i + 1)
            let art := match p.head? with
              | some (.w f) => if (f.head?.map fun ch => [97, 101, 105, 111, 117].contains ch).getD false then w!"an" else w!"a"
              | _ => w!"a"
            Chunk.w art :: p
        | _ => []
      -- (`$2$ and $3$ are the primes less than $5$`: each of them is one, and every one is one of them)
      if definite then
        -- (the last plural before the phrases of the noun, `numbers` in `the prime numbers less than $5$`)
        let at_ := (List.range head).reverse.find? fun i => match (pred[i]? : Option Chunk) with
          | some (.w w) => w.length > 2 && w.getLast? == some 115 && ![w!"ss", w!"us", w!"is"].contains (w.drop (w.length - 2))
          | _ => false
        (at_.toList.flatMap fun i => (singularAt i).map fun p => (i, p)).filterMap fun (i, p) => do
        let .claims tp bs cls ← sentence (lead ++ mk p) | none
        -- (the letter behind the noun: its own, `the primes $p$ with $p<5$`, or a new one)
        let (np, z) : List Chunk × Codes := match p.drop (i + 2) with
          | .m [.id y] :: _ => (p.drop 1, y)
          | rest => ((p.drop 1).take (i + 1) ++ [.m [.id w!"\\oneofthem"]] ++ rest, w!"\\oneofthem")
        let a ← readFormula x
        let b ← readFormula y
        some (.claims tp bs (cls ++ [{ cites := [], clause := .forEveryNP (.fact (.lor (.chain (.id z) [(.eq, a)]) (.chain (.id z) [(.eq, b)]))) np }]))
      else
      (pred :: singularAt (head - 1)).filterMap fun p => sentence (lead ++ mk p)
    | _ => []
  -- (also after the binder of an indefinite object, `Any two bases of a finite-dimensional vector
  -- space …`: `for every finite-dimensional vector space $X$, any two bases of $X$ …`)
  let anyTwo : List Sent := anyTwoAt lead cs ++ nested.flatMap fun cs' =>
    match cs'.findIdx? (fun c => match c with | .p 44 => true | _ => false) with
    | some k => if (match cs' with | .w f :: _ => f == w!"for" | _ => false) then anyTwoAt (lead ++ cs'.take (k + 1)) (cs'.drop (k + 1)) else []
    | none => []
  -- `$N$ contains $H$`, `$N$ contains the commutator subgroup of $G$`: `… is a subset of $N$`;
  -- `$A$ contains $x$`: `$x\in A$`
  let rec containsForm (asMember : Bool) : Nat → List Chunk → Option (List Chunk)
    | 0, _ => none
    | f + 1, cs =>
      match cs with
      | .m x :: .w c :: rest =>
        if c != w!"contains" || !single x then (containsForm asMember f (.w c :: rest)).map (.m x :: ·) else
        let obj := rest.takeWhile fun ch => match ch with
          | .w w => ![w!"and", w!"or", w!"if", w!"iff", w!"then", w!"since", w!"so", w!"but", w!"for", w!"whenever"].contains w
          | .m _ | .p 45 => true
          | _ => false
        let after := rest.drop obj.length
        match obj with
        | [.m y] =>
          if asMember then some ([.m (y ++ [.cmd w!"in"] ++ x)] ++ after)
          else some ([.m (y ++ [.cmd w!"subseteq"] ++ x)] ++ after)
        | .w t :: _ =>
          if asMember || t != w!"the" then none else
          some (obj ++ [.w w!"is", .w w!"a", .w w!"subset", .w w!"of", .m x] ++ after)
        | _ => none
      | c :: rest => (containsForm asMember f rest).map (c :: ·)
      | [] => none
  let contains : List Sent := [false, true].filterMap fun asMember => do
    let cs' ← containsForm asMember (cs.length + 1) cs
    sentence (lead ++ cs')
  -- `For all $n\in\mathbb{N}$, the number of subsets of a set of $n$ elements is $2^n$`, in a
  -- result: the claim about the notion of the binder's variables (`For …, we have that …`), when
  -- it is no definition of the words
  let binderClaim : List Sent := Id.run do
    let .w f :: _ := cs | return []
    if !generic || lower f != w!"for" then return []
    let some k := cs.findIdx? (fun c => match c with | .p 44 => true | _ => false) | return []
    let .w t :: _ := cs.drop (k + 1) | return []
    if lower t != w!"the" then return []
    (sentence (lead ++ cs.take (k + 1) ++ [.w w!"we", .w w!"have", .w w!"that"] ++ cs.drop (k + 1))).toList
  -- `A compact subset of a Hausdorff space is closed.`, in a result: a statement about every
  -- object of the noun phrase (`Every compact subset …`)
  -- `Every ideal $M$ of $R$ is maximal if and only if $R/M$ is a field.`: `For every ideal $M$
  -- of $R$, $M$ is maximal if and only if …`, the letter bound for the whole sentence
  let everyVar (cs : List Chunk) : Option (List Chunk) := do
    let .w e :: rest := cs | none
    if !(e == w!"every" || e == w!"each") then none
    -- (a letter, or a map with its signature: `every monotone function $f\colon[a,b]\to\mathbb{R}$`)
    let sigName (ts : List MTok) : Option Codes := match readSig ts with
      | some (.sig (.id f) _ _) => some f
      | _ => none
    let vi ← rest.findIdx? fun c => match c with | .m [.id _] => true | .m ts => (sigName ts).isSome | _ => false
    let x ← match rest[vi]? with
      | some (.m [.id x]) => some x
      | some (.m ts) => sigName ts
      | _ => none
    if vi == 0 || !((rest.take vi).all fun c => match c with | .w _ | .p 45 => true | _ => false) then none
    if insideArticle rest vi then none
    -- (a letter after a preposition is the object of a complement, `every subset of $X$`, and
    -- not the letter of the noun phrase: the claim is about the subsets, not about `X`)
    if (match rest[vi - 1]? with
        | some (.w w) => [w!"of", w!"in", w!"on", w!"over", w!"to", w!"from", w!"with", w!"at", w!"by", w!"for", w!"containing",
            w!"than", w!"modulo", w!"dividing", w!"through", w!"between", w!"without", w!"into", w!"onto", w!"under", w!"except"].contains w
        | _ => false) then none
    let ii ← rest.findIdx? fun c => match c with
      | .w w => [w!"is", w!"has", w!"satisfies", w!"divides", w!"lies", w!"belongs", w!"contains", w!"equals"].contains w
      | _ => false
    if ii <= vi then none
    if (rest.take ii).any (fun c => match c with | .p _ => true | _ => false) && !((rest.take ii).all fun c => match c with | .p 45 | .w _ | .m _ => true | _ => false) then none
    -- (`each element $x$ of $A$ is positive, and $B$ is not empty`: the second statement is not about each such object)
    let vp := rest.drop ii
    let said := vp.take (((List.range vp.length).find? fun i => (anyKw linkWords (vp.drop i)).isSome).getD vp.length)
    if (List.range said.length).any fun i => match said.drop i with
      | .w j :: r => [w!"and", w!"but", w!"so", w!"hence", w!"while", w!"whereas"].contains j && ownStatement r && !namesOuter [.id x] r
      | _ => false then none
    -- (`each element $x$ of $A$ is positive if and only if $x>3$, and $B$ is not empty`: a comma ends what stands behind the link)
    if (List.range vp.length).any fun i => i > said.length && match vp.drop i with
      | .p 44 :: .w j :: r => nextWords.contains j && ownStatement r && !namesOuter [.id x] r
      | _ => false then none
    some ([.w w!"for", .w w!"every"] ++ rest.take ii ++ [.p 44, .m [.id x]] ++ rest.drop ii)
  -- `Between any two real numbers there is a rational number.`: `For all real numbers $x,y$ with
  -- $x\neq y$, there is a rational number $q$ with $\min(x,y)<q<\max(x,y)$.` (two numbers are
  -- distinct)
  let between2 : List Sent := Id.run do
    if !generic then return []
    let .w b :: rest := cs | return []
    if b != w!"between" then return []
    let rest := match rest with
      | .w a :: r => if a == w!"any" || a == w!"every" then r else rest
      | _ => rest
    let .w t :: rest := rest | return []
    if t != w!"two" then return []
    let rest := match rest with
      | .w d :: r => if d == w!"distinct" || d == w!"different" then r else rest
      | _ => rest
    let some k := rest.findIdx? (fun c => match c with | .w w => w == w!"there" | _ => false) | return []
    let noun := rest.take k
    let .w _ :: .w is :: .w art :: r2 := rest.drop k | return []
    if !(is == w!"is" || is == w!"exists") || !(art == w!"a" || art == w!"an") then return []
    let noun2 := r2.filter fun c => match c with | .p 46 => false | _ => true
    if noun.isEmpty || noun2.isEmpty || !plainWords noun || !plainWords noun2 then return []
    let (x, y, q) := (nestVar avoid cs 0, nestVar avoid cs 1, nestVar avoid cs 2)
    let mm (m : Codes) : List MTok := [.cmd m, .sym 40, .id x, .sym 44, .id y, .sym 41]
    (sentence ([.w w!"for", .w w!"all"] ++ noun ++ [.m [.id x, .sym 44, .id y], .w w!"with", .m [.id x, .cmd w!"neq", .id y], .p 44,
      .w w!"there", .w w!"is", .w art] ++ noun2 ++ [.m [.id q], .w w!"with", .m (mm w!"min" ++ [.sym 60, .id q, .sym 60] ++ mm w!"max"), .p 46])).toList
  -- `There is no largest prime.`: `For every prime $x$ there is a prime $y$ with $y>x$.`
  -- (`smallest`: `y<x`)
  let noLargest : List Sent := Id.run do
    if !generic then return []
    let .w t :: .w i :: .w n :: .w sup :: rest := cs | return []
    if t != w!"there" || !(i == w!"is" || i == w!"exists") || n != w!"no" then return []
    let large := [w!"largest", w!"greatest", w!"biggest"].contains sup
    if !large && ![w!"smallest", w!"least"].contains sup then return []
    let noun := rest.filter fun c => match c with | .p 46 => false | _ => true
    if noun.isEmpty || !plainWords noun then return []
    let (x, y) := (nestVar avoid cs 0, nestVar avoid cs 1)
    (sentence ([.w w!"for", .w w!"every"] ++ noun ++ [.m [.id x], .w w!"there", .w w!"is", .w w!"a"] ++ noun ++
      [.m [.id y], .w w!"with", .m [.id y, .sym (if large then 62 else 60), .id x], .p 46])).toList
  -- `A differentiable function whose derivative is zero everywhere is constant.`: `For every
  -- differentiable function $X$, if the derivative of $X$ is zero everywhere, then $X$ is
  -- constant.` (the clause ends before the last verb)
  let whoseAlt : List Sent := Id.run do
    if !generic then return []
    let .w q :: rest := cs | return []
    if ![w!"every", w!"each", w!"any", w!"a", w!"an"].contains (lower q) then return []
    let some w := rest.findIdx? (fun c => match c with | .w x => x == w!"whose" | _ => false) | return []
    let np := rest.take w
    if np.isEmpty || !plainWords np then return []
    let after := rest.drop (w + 1)
    let some j1 := after.findIdx? (fun c => match c with | .w x => x == w!"is" || x == w!"are" | _ => false) | return []
    let words := after.take j1
    if words.isEmpty || !plainWords words then return []
    let verbs := [w!"is", w!"are", w!"has", w!"have", w!"converges", w!"contains", w!"divides", w!"equals", w!"lies", w!"attains"]
    let some (_, j2) := ((after.drop (j1 + 1)).zipIdx.filter fun (c, _) => match c with | .w x => verbs.contains x | _ => false).getLast?
      | return []
    let rel := (after.drop (j1 + 1)).take j2
    if rel.isEmpty then return []
    let main := (after.drop (j1 + 1)).drop j2
    let x := nestVar avoid cs 0
    (sentence ([.w w!"for", .w w!"every"] ++ np ++ [.m [.id x], .p 44, .w w!"if", .w w!"the"] ++ words ++ [.w w!"of", .m [.id x]] ++
      [after[j1]!] ++ rel ++ [.p 44, .w w!"then", .m [.id x]] ++ main)).toList
  -- `There is no rational number whose square is $2$.`: `There is no rational number $X$ such
  -- that the square of $X$ is $2$.`
  let thereWhose : List Sent := Id.run do
    let .w t :: .w i :: .w d :: rest := cs | return []
    if t != w!"there" || !(i == w!"is" || i == w!"exists") || ![w!"no", w!"a", w!"an"].contains d then return []
    let some w := rest.findIdx? (fun c => match c with | .w x => x == w!"whose" | _ => false) | return []
    let np := rest.take w
    if np.isEmpty || !plainWords np then return []
    let after := rest.drop (w + 1)
    let some j := after.findIdx? (fun c => match c with | .w x => x == w!"is" || x == w!"are" | _ => false) | return []
    let words := after.take j
    if words.isEmpty || !plainWords words then return []
    let x := nestVar avoid cs 0
    (sentence ([.w t, .w i, .w d] ++ np ++ [.m [.id x], .w w!"such", .w w!"that", .w w!"the"] ++ words ++
      [.w w!"of", .m [.id x]] ++ after.drop j)).toList
  -- `There is a group that is not abelian.`: `There is a group $X$ such that $X$ is not
  -- abelian.`; with a letter, `There is a group $G$ that is not abelian.`; `There is a real
  -- number dominated by $2$.`: `… $X$ such that $X$ is dominated by $2$.`
  let thereThat : List Sent := Id.run do
    let .w t :: .w i :: .w d :: rest := cs | return []
    if t != w!"there" || !(i == w!"is" || i == w!"exists") || ![w!"no", w!"a", w!"an"].contains d then return []
    let np := rest.takeWhile fun c => match c with
      | .w x => !(x == w!"that" || x == w!"which" || x == w!"by" || x == w!"such" || x == w!"with" || x == w!"whose")
      | .p 45 => true
      | _ => false
    if np.isEmpty then return []
    let read (np : List Chunk) (x : List MTok) (after : List Chunk) : List Sent :=
      (sentence ([.w t, .w i, .w d] ++ np ++ [.w w!"such", .w w!"that", .m x] ++ after)).toList
    match rest.drop np.length with
    | .w th :: .w v :: after =>
      if th == w!"by" then
        -- (the word before `by` is the form of the verb)
        if np.length < 2 then return [] else
        let x := nestVar avoid cs 0
        return read (np.dropLast ++ [.m [.id x]]) [.id x] ([.w w!"is"] ++ np.drop (np.length - 1) ++ [.w th, .w v] ++ after)
      if !(th == w!"that" || th == w!"which") || !([w!"is", w!"has"].contains v) then return []
      let x := nestVar avoid cs 0
      return read (np ++ [.m [.id x]]) [.id x] ([.w v] ++ after)
    | .w th :: (.m ts) :: after =>
      if th != w!"by" || np.length < 2 then return [] else
      let x := nestVar avoid cs 0
      return read (np.dropLast ++ [.m [.id x]]) [.id x] ([.w w!"is"] ++ np.drop (np.length - 1) ++ [.w th, .m ts] ++ after)
    | .m [.id x] :: .w th :: .w v :: after =>
      if !(th == w!"that" || th == w!"which") || !([w!"is", w!"has"].contains v) then return []
      return read (np ++ [.m [.id x]]) [.id x] ([.w v] ++ after)
    | _ => return []
  -- `The order of every element of $G$ divides the order of $G$.`: `For every element $X$ of
  -- $G$, the order of $X$ divides the order of $G$.`
  let theOfEvery : List Sent := Id.run do
    if !generic then return []
    let .w t :: rest := cs | return []
    if t != w!"the" then return []
    let some k := (List.range rest.length).find? fun i => match (rest[i]? : Option Chunk), (rest[i + 1]? : Option Chunk) with
        | some (.w o), some (.w e) => o == w!"of" && (e == w!"every" || e == w!"each")
        | _, _ => false
      | return []
    let words := rest.take k
    if words.isEmpty || !plainWords words then return []
    let after := rest.drop (k + 2)
    let verbs := [w!"is", w!"are", w!"divides", w!"equals", w!"has", w!"lies", w!"belongs", w!"exceeds", w!"contains"]
    let some j := after.findIdx? (fun c => match c with | .w x => verbs.contains x | _ => false) | return []
    let np := after.take j
    let head := np.takeWhile fun c => match c with | .w x => ![w!"of", w!"in", w!"on"].contains x | .p 45 => true | _ => false
    if head.isEmpty || !plainWords head then return []
    let x := nestVar avoid cs 0
    (sentence ([.w w!"for", .w w!"every"] ++ head ++ [.m [.id x]] ++ np.drop head.length ++ [.p 44, .w w!"the"] ++ words ++
      [.w w!"of", .m [.id x]] ++ after.drop j)).toList
  -- `If $ab=0$ for $a,b\in R$, then $a=0$ or $b=0$.`: `For all $a,b\in R$, if $ab=0$, then …`,
  -- where the conclusion speaks of the letters. Where it does not (`If $f(x)$ is an integer for
  -- $x\in A$, then $f$ is bounded.`), the binder belongs to the condition alone: `If for all
  -- $x\in A$, $f(x)$ is an integer, then $f$ is bounded.` With one letter of either kind there is
  -- no reading.
  let ifFor : List Sent := Id.run do
    let .w i :: rest := cs | return []
    if i != w!"if" then return []
    let some k := (List.range rest.length).find? fun j => match (rest[j]? : Option Chunk), (rest[j + 1]? : Option Chunk),
          (rest[j + 2]? : Option Chunk), (rest[j + 3]? : Option Chunk) with
        | some (.w f), some (.m ts), some (.p 44), some (.w t) => f == w!"for" && t == w!"then" && (binderMath ts).isSome
        | _, _, _, _ => false
      | return []
    let cond := rest.take k
    let .m ts := rest[k + 1]! | return []
    if cond.isEmpty then return []
    let some (vs, _) := binderMath ts | return []
    let concl := rest.drop (k + 3)
    -- (a letter that the conclusion binds again, `then $f(x)>0$ for all $x>0$`, is another one)
    let bindsIn (ts : List MTok) (v : Codes) : Bool := match binderMath ts with
      | some (us, _) => us.contains v
      | none => false
    let again (v : Codes) : Bool := (List.range concl.length).any fun i => match (concl[i]? : Option Chunk), (concl[i + 1]? : Option Chunk) with
      | some (.w w), some (.m ts) => [w!"for", w!"all", w!"every", w!"each", w!"any", w!"some"].contains (lower w) && bindsIn ts v
      | _, _ => false
    let named (v : Codes) : Bool := concl.any fun c => match c with
      | .m ts | .d ts _ => ts.any fun t => match t with
        | .id x => x == v
        | .cmd x => 92 :: x == v
        | _ => false
      | _ => false
    let used := vs.filter fun v => named v && !again v
    if used.length == vs.length then
      (sentence (lead ++ [.w w!"for", .w w!"all", .m ts, .p 44, .w w!"if"] ++ cond ++ rest.drop (k + 2))).toList
    else if used.isEmpty then
      (sentence (lead ++ [.w w!"if", .w w!"for", .w w!"all", .m ts, .p 44] ++ cond ++ rest.drop (k + 2))).toList
    else return []
  -- `A group in which every element has order at most $2$ is abelian.`: `For every group $X$, if
  -- every element of $X$ has order at most $2$, then $X$ is abelian.` (the clause ends before
  -- the last verb)
  let inWhich : List Sent := Id.run do
    if !generic then return []
    let .w q :: rest := cs | return []
    if ![w!"every", w!"each", w!"any", w!"a", w!"an"].contains (lower q) then return []
    let some w := (List.range rest.length).find? (fun i => match (rest[i]? : Option Chunk), (rest[i + 1]? : Option Chunk) with
        | some (.w a), some (.w b) => a == w!"in" && b == w!"which"
        | _, _ => false) | return []
    let np := rest.take w
    if np.isEmpty || !plainWords np then return []
    let after := rest.drop (w + 2)
    let verbs := [w!"is", w!"are", w!"has", w!"have", w!"divides", w!"equals", w!"lies", w!"contains", w!"commutes", w!"converges"]
    let some (_, j) := (after.zipIdx.filter fun (c, _) => match c with | .w x => verbs.contains x | _ => false).getLast? | return []
    let clause := after.take j
    let main := after.drop j
    let .w e :: crest := clause | return []
    if ![w!"every", w!"each", w!"no", w!"all"].contains e then return []
    let some v := crest.findIdx? (fun c => match c with | .w x => verbs.contains x | _ => false) | return []
    let noun := crest.take v
    if noun.isEmpty || !plainWords noun then return []
    let x := nestVar avoid cs 0
    let built := [.w w!"for", .w w!"every"] ++ np ++ [.m [.id x], .p 44, .w w!"if", .w e] ++ noun ++ [.w w!"of", .m [.id x]] ++
      crest.drop v ++ [.p 44, .w w!"then", .m [.id x]] ++ main
    (sentence built <|> sentence (chunkForms (built.length + 1) built)).toList
  -- `Every graph with $n$ vertices and at least $n$ edges contains a cycle.`: `For every graph
  -- $X$ with $n$ vertices and at least $n$ edges, $X$ contains a cycle.` (the letter after the
  -- noun's words, before its complements)
  let everyNoVarOf (cs : List Chunk) : Option (List Chunk) := do
    if !generic then none
    let .w q :: rest := cs | none
    if ![w!"every", w!"each", w!"any"].contains (lower q) then none
    let verbs := [w!"is", w!"are", w!"has", w!"have", w!"contains", w!"divides", w!"equals", w!"lies", w!"converges",
      w!"attains", w!"admits", w!"satisfies"]
    let j ← rest.findIdx? (fun c => match c with | .w x => verbs.contains x | _ => false)
    let np := rest.take j
    let head := np.takeWhile fun c => match c with | .w x => ![w!"with", w!"of", w!"on", w!"in", w!"over"].contains x | .p 45 => true | _ => false
    if head.isEmpty || !plainWords head || head.length == np.length then none
    if !(np.drop head.length).any (fun c => match c with | .w x => x == w!"and" | _ => false) then none
    let x := nestVar avoid cs 0
    some ([.w w!"for", .w w!"every"] ++ head ++ [.m [.id x]] ++ np.drop head.length ++ [.p 44, .m [.id x]] ++ rest.drop j)
  let everyNoVar : List Sent := ((everyNoVarOf cs).bind fun c => sentence (lead ++ c)).toList
  -- `Every continuous function on $[a,b]$ is bounded.`: `For every continuous function
  -- $f\colon[a,b]\to\mathbb{R}$, $f$ is bounded.` (the letters of the domain bound with it)
  let everyOn : List Sent := Id.run do
    if !generic then return []
    let .w q :: rest := cs | return []
    if ![w!"every", w!"each", w!"any", w!"a", w!"an"].contains (lower q) then return []
    let some k := (List.range rest.length).find? fun i => match (rest[i]? : Option Chunk), (rest[i + 1]? : Option Chunk) with
        | some (.w o), some (.m _) => o == w!"on" && i > 0
        | _, _ => false
      | return []
    let words := rest.take k
    if !plainWords words || !(match words.getLast? with | some (.w w) => w == w!"function" | _ => false) then return []
    let .m d := rest[k + 1]! | return []
    let used := avoid ++ cs.flatMap fun c => match c with
      | .m ts => ts.filterMap fun t => match t with | .id v => some v | _ => none
      | _ => []
    let some f := [w!"f", w!"g", w!"h"].find? (!used.contains ·) | return []
    let after := rest.drop (k + 2)
    let .w _ :: _ := after | return []
    (sentence (lead ++ [.w w!"for", .w w!"every"] ++ words ++ [.m ([.id f, .sym 58] ++ d ++ [.cmd w!"to", .id w!"\\mathbb{R}"]), .p 44, .m [.id f]] ++
      after)).toList
  let everyV : List Sent := if !generic then [] else
    ((everyVar cs).bind fun cs' => sentence (lead ++ cs')).toList
  -- `Every increasing sequence that is bounded above converges.`: `Every increasing sequence
  -- bounded above converges.`, the words after `that is` after the noun
  let relFree : List Sent := Id.run do
    let some i := (List.range cs.length).find? fun i => match (cs[i]? : Option Chunk), (cs[i + 1]? : Option Chunk), (cs[i + 2]? : Option Chunk), (cs[i + 3]? : Option Chunk) with
        | some (.w t), some (.w b), some (.w _), some _ => i > 1 && (t == w!"that" || t == w!"which") && (b == w!"is" || b == w!"are")
        | _, _, _, _ => false
      | return []
    -- (only inside a subject that a quantifier or an article opens)
    let some (.w q) := (cs[0]? : Option Chunk) | return []
    if ![w!"every", w!"each", w!"any", w!"a", w!"an", w!"all"].contains (lower q) then return []
    let cs' := cs.take i ++ cs.drop (i + 2)
    let mut acc := (sentence (lead ++ cs')).toList
    if generic && (lower q == w!"a" || lower q == w!"an") then
      acc := acc ++ (sentence (lead ++ .w w!"every" :: cs'.drop 1)).toList
    -- (or the words of the clause before the noun, as adjectives: `Every bounded above increasing
    -- sequence converges.`; the relative clause ends before the last verb)
    if generic && (lower q != w!"all") then
      let verbs := [w!"is", w!"are", w!"has", w!"have", w!"converges", w!"converge", w!"contains", w!"lies", w!"attains",
        w!"divides", w!"equals", w!"satisfies", w!"admits", w!"diverges"]
      let after := cs.drop (i + 2)
      if let some (_, j) := (after.zipIdx.filter fun (c, _) => match c with | .w w => verbs.contains w | _ => false).getLast? then
        let rel := after.take j
        let np := (cs.take i).drop 1
        if !rel.isEmpty && rel.all (fun c => match c with | .w _ | .p 45 => true | _ => false) &&
            np.all (fun c => match c with | .w _ | .p 45 | .m _ => true | _ => false) then
          acc := acc ++ (sentence (lead ++ [.w w!"every"] ++ rel ++ np ++ after.drop j)).toList
    return acc
  -- `The image of a compact space under a continuous map is compact.`: as `A continuous image
  -- of a compact space is compact.` (the image of every such space under every such map)
  let cs : List Chunk := Id.run do
    if !generic then return cs
    let .w t :: .w i :: .w o :: rest := cs | return cs
    if !(lower t == w!"the" && i == w!"image" && o == w!"of") then return cs
    let some u := rest.findIdx? (fun c => match c with | .w w => w == w!"under" | _ => false) | return cs
    let after := rest.drop (u + 1)
    let .w a :: more := after | return cs
    if !(a == w!"a" || a == w!"an") then return cs
    let adjs := more.takeWhile fun c => match c with | .w w => w != w!"map" && w != w!"function" && w != w!"is" && w != w!"are" | .p 45 => true | _ => false
    let .w m :: tail := more.drop adjs.length | return cs
    if adjs.isEmpty || !(m == w!"map" || m == w!"function") then return cs
    let art := match adjs.head? with
      | some (.w w) => if (w.head?.map fun ch => [97, 101, 105, 111, 117].contains ch).getD false then w!"an" else w!"a"
      | _ => w!"a"
    return [.w art] ++ adjs ++ [.w w!"image", .w w!"of"] ++ rest.take u ++ tail
  let generic' : List Sent := Id.run do
    if !generic then return []
    let .w a :: rest := cs | return []
    if !(lower a == w!"a" || lower a == w!"an") then return []
    let ev := .w w!"every" :: rest
    let mut acc := (sentence (lead ++ ev) <|> sentence (lead ++ chunkForms (ev.length + 1) ev)).toList ++
      ((everyVar ev).bind fun cs' => sentence (lead ++ cs')).toList ++
      ((everyNoVarOf ev).bind fun cs' => sentence (lead ++ cs')).toList
    -- (and its nested indefinites: `A compact subset of a Hausdorff space is closed.`)
    -- (`A continuous image of a connected space is connected.`: the image of every such map,
    -- as `The continuous image of …`)
    let starts := if rest.any (fun c => match c with | .w w => w == w!"image" | _ => false) then [ev, .w w!"the" :: rest] else [ev]
    for st in starts do
      let mut cur := st
      for _ in [0:5] do
        match nestedIndef avoid generic cur with
        | some cs' =>
          cur := cs'
          if let some sn := sentence (lead ++ cs') <|> sentence (lead ++ chunkForms (cs'.length + 1) cs') <|>
              ((postIf cs').bind fun c => sentence (lead ++ c)) then acc := acc ++ [sn]
        | none => break
    return acc
  -- `$n$ has a divisor $d$ such that $1<d<n$`: as `there is a divisor $d$ of $n$ such that …`
  -- (the noun's complement the subject, as `$n$ has a divisor $d$` reads)
  let hasSuchThat : List Sent := Id.run do
    let .m subj :: .w h :: .w a :: rest := cs | return []
    if h != w!"has" || !(a == w!"a" || a == w!"an") then return []
    let ws := rest.takeWhile fun c => match c with
      | .w w => ![w!"of", w!"with", w!"in", w!"on", w!"at", w!"over", w!"to", w!"from", w!"such", w!"and", w!"or"].contains w
      | .p 45 => true
      | _ => false
    let .m v :: .w s1 :: .w t1 :: more := rest.drop ws.length | return []
    if ws.isEmpty || s1 != w!"such" || t1 != w!"that" then return []
    if !(match v with | [.id _] => true | _ => subName v) then return []
    if (readFormula subj).isNone then return []
    return (sentence (lead ++ [.w w!"there", .w w!"is", .w a] ++ ws ++ [.m v, .w w!"of", .m subj, .w w!"such", .w w!"that"] ++ more)).toList
  -- `All subgroups of an abelian group are normal.`: as `Every subgroups of …` (`allAreSent`),
  -- and its nested indefinites
  let allForm : List Sent := Id.run do
    let some ev := allAreSent cs | return []
    let mut acc : List Sent := []
    let mut cur := ev
    for _ in [0:5] do
      match nestedIndef avoid generic cur with
      | some cs' =>
        cur := cs'
        if let some sn := sentence (lead ++ cs') <|> sentence (lead ++ chunkForms (cs'.length + 1) cs') then acc := acc ++ [sn]
      | none => break
    return acc
  -- the verbs that the article defines (`verbs`: their words after a singular subject), said
  -- of every, of some or of no object of a noun phrase: `Every NP VERBs $y$.` as `For every NP
  -- $X$, $X$ VERBs $y$.`; `Some NP VERBs $y$.` and `There is a NP that VERBs $y$.` as `There is
  -- a NP $X$ such that $X$ VERBs $y$.`; `No NP VERBs $y$.` as `There is no NP $X$ such that $X$
  -- VERBs $y$.`
  let verbAlts : List Sent := Id.run do
    if verbs.isEmpty then return []
    let startsWith (xs : List Chunk) (v : List Codes) : Bool :=
      !v.isEmpty && v.length ≤ xs.length && (v.zip xs).all fun (w, c) => match c with | .w w' => w == w' | _ => false
    -- (the verb of the sentence: not one after `that`, the verb of a clause of the noun phrase)
    let verbAt (xs : List Chunk) : Option Nat :=
      (List.range xs.length).find? fun i => verbs.any (startsWith (xs.drop i)) &&
        !(i > 0 && match xs[i - 1]? with | some (.w w) => w == w!"that" || w == w!"which" | _ => false)
    let withLetter (np : List Chunk) : Option (List Chunk × Codes) := npWithLetter (nestVar avoid cs 0) np
    let an (np : List Chunk) : Codes := match np with
      | .w w :: _ => if [97, 101, 105, 111, 117].contains (w.headD 0) then w!"an" else w!"a"
      | _ => w!"a"
    let read (cs' : List Chunk) : List Sent := (sentence (lead ++ cs')).toList
    -- (a verb after `that`: the clause of a noun phrase, `every NP that VERBs $y$`; the noun
    -- phrase before it, and the clause about its letter, `such that $X$ VERBs $y$`)
    let relAt (xs : List Chunk) : Option Nat :=
      (List.range xs.length).find? fun i => i > 0 && verbs.any (startsWith (xs.drop i)) &&
        (match xs[i - 1]? with | some (.w w) => w == w!"that" || w == w!"which" | _ => false)
    let subject (np : List Chunk) : Option (List Chunk × Codes × List Chunk) := do
      match relAt np with
      | some i =>
        let (head, x) ← withLetter (np.take (i - 1))
        some (head, x, [.m [.id x]] ++ np.drop i)
      | none =>
        let (head, x) ← withLetter np
        some (head, x, [])
    match cs with
    | .w q0 :: rest =>
      let q := lower q0
      if [w!"every", w!"each", w!"any", w!"some", w!"no"].contains q then
        let some i := verbAt rest | return []
        let some (np, x, rel) := subject (rest.take i) | return []
        let vp := [Chunk.m [.id x]] ++ rest.drop i
        if q == w!"some" || q == w!"no" then
          let a := if q == w!"no" then q else an np
          let cond := [Chunk.w w!"such", .w w!"that"] ++ (if rel.isEmpty then [] else rel ++ [.w w!"and"])
          return read ([.w w!"there", .w w!"is", .w a] ++ np ++ cond ++ vp)
        -- (`every NP that VERBs $y$ …`: `for every NP $X$, if $X$ VERBs $y$, then $X$ …`)
        if rel.isEmpty then return read ([.w w!"for", .w w!"every"] ++ np ++ [.p 44] ++ vp)
        return read ([.w w!"for", .w w!"every"] ++ np ++ [.p 44, .w w!"if"] ++ rel ++ [.p 44, .w w!"then"] ++ vp)
      -- (`there is a NP that VERBs …`)
      if q == w!"there" then
        let .w is :: .w a :: r := rest | return []
        if !(is == w!"is" || is == w!"exists") || ![w!"a", w!"an", w!"no"].contains a then return []
        let some i := relAt r | return []
        let some (np, x) := withLetter (r.take (i - 1)) | return []
        return read ([.w w!"there", .w is, .w a] ++ np ++ [.w w!"such", .w w!"that", .m [.id x]] ++ r.drop i)
      return []
    | _ => return []
  return out ++ setSuchOf cs ++ hasSuchThat ++ theSet.toList ++ theNotion.toList ++ inEvery ++ pairs ++ same ++ letPair ++ genericSame ++ anyTwo ++ bothIs ++ contains ++ binderClaim ++ everyV ++ relFree ++ between2 ++ noLargest ++ whoseAlt ++ thereWhose ++ thereThat ++ theOfEvery ++ ifFor ++ inWhich ++ everyNoVar ++ everyOn ++ generic' ++ allForm ++ verbAlts ++
    (if generic then ((postIf cs).bind fun c => sentence c <|> sentence (lead ++ c)).toList else [])

/-- The formal restatement of `INFORMAL, that is, FORMAL`, read on its own: the reading of the
sentence when its reading as a whole does not compile. -/
def thatIsSentence (s : Sentence) : Option Sent := do
  let cs ← chunks (s.toks.length + 1) s.toks []
  let r ← skipThatIs cs
  sentence0 r

/-- The words at the start of a convention of the article that say how long it holds, and
the rest: `Throughout,`, `In this paper,`, `From now on,` (to the end of the article: `true`),
`Throughout this section,`, `In this section,` (to the end of the section). -/
def scopeLead (cs : List Chunk) : Option (Bool × List Chunk) :=
  let comma (r : List Chunk) : List Chunk := match r with
    | .p 44 :: r' => r'
    | _ => r
  let lowerFirst : List Chunk := match cs with
    | .w w :: r => .w (lower w) :: r
    | _ => cs
  let sect : List (List Codes) := [
    [w!"throughout", w!"this", w!"section"], [w!"throughout", w!"the", w!"section"], [w!"in", w!"this", w!"section"],
    [w!"for", w!"the", w!"rest", w!"of", w!"this", w!"section"], [w!"for", w!"the", w!"rest", w!"of", w!"the", w!"section"]]
  let wide : List (List Codes) := [
    [w!"throughout", w!"this", w!"paper"], [w!"throughout", w!"the", w!"paper"], [w!"throughout", w!"this", w!"article"],
    [w!"throughout", w!"the", w!"article"], [w!"throughout", w!"this", w!"note"], [w!"throughout", w!"the", w!"text"],
    [w!"in", w!"this", w!"paper"], [w!"in", w!"this", w!"article"], [w!"in", w!"this", w!"note"],
    [w!"for", w!"the", w!"rest", w!"of", w!"this", w!"paper"], [w!"for", w!"the", w!"rest", w!"of", w!"the", w!"paper"],
    [w!"for", w!"the", w!"rest", w!"of", w!"this", w!"article"], [w!"for", w!"the", w!"rest", w!"of", w!"the", w!"article"],
    [w!"from", w!"now", w!"on"], [w!"in", w!"the", w!"sequel"], [w!"in", w!"what", w!"follows"], [w!"henceforth"],
    [w!"throughout"]]
  (sect.findSome? fun ws => (kw ws lowerFirst).map fun r => (false, comma r)) <|>
  (wide.findSome? fun ws => (kw ws lowerFirst).map fun r => (true, comma r))

/-- What a convention that binds letters says, as a sentence `let B.` or `fix B.`: `let B`,
`fix B`, `we fix B`, `we let B`; `$K$ denotes a field`, `$G$ and $H$ are groups`, `$X$ will
denote a metric space` (`let $K$ be a field`). -/
def conventionBody (r : List Chunk) : Option (List Chunk) :=
  let r : List Chunk := match r with
    | .w w :: r' => .w (lower w) :: r'
    | _ => r
  ((kw [w!"let"] r).map fun _ => r) <|> ((kw [w!"fix"] r).map fun _ => r) <|>
  ((kw [w!"we", w!"fix"] r).map fun r' => .w w!"fix" :: r') <|>
  ((kw [w!"we", w!"let"] r).map fun r' => .w w!"let" :: r') <|>
  ((kw [w!"we", w!"consider"] r).map fun r' => .w w!"fix" :: r') <|> do
    let letters := r.takeWhile fun c => match c with
      | .m _ | .p 44 => true
      | .w w => w == w!"and"
      | _ => false
    if !(letters.any fun c => match c with | .m _ => true | _ => false) then none
    let rest := r.drop letters.length
    let verbs : List (List Codes) := [
      [w!"will", w!"always", w!"denote"], [w!"always", w!"denotes"], [w!"always", w!"denote"], [w!"will", w!"denote"],
      [w!"will", w!"be"], [w!"shall", w!"denote"], [w!"shall", w!"be"], [w!"denotes"], [w!"denote"],
      [w!"stands", w!"for"], [w!"stand", w!"for"], [w!"is"], [w!"are"]]
    let np ← verbs.findSome? fun v => kw v rest
    some ([.w w!"let"] ++ letters ++ [.w w!"be"] ++ np)

def parsePlainSentence (s : Sentence) : Option Sent := do
  match s.toks with
  -- the heading of a case (`\item \emph{…}`)
  | ⟨.cmd h, _, _⟩ :: rest =>
    if h == w!"@heading" then caseHeading (← chunks (rest.length + 1) rest [])
    -- the heading of a paragraph of a proof (`\emph{Signed coefficients.}`) organizes it
    else if h == w!"@paraheading" then
      if rest.all (fun p => match p.tok with | .word _ | .punct _ => true | _ => false) then some .organizes
      else sentence (← chunks (rest.length + 1) rest [])
    else sentence (← chunks (s.toks.length + 1) s.toks [])
  | _ =>
    let cs ← chunks (s.toks.length + 1) s.toks []
    -- (the forms of a definition, where the sentence is otherwise not read; not in a proof)
    let inDef := match s.ctx.kind with | .result e => e.take 3 == w!"def" | _ => false
    let define (_ : Unit) : Option Sent := if s.ctx.kind == .proof then none else
      (defSentence inDef cs).filter (!namesNothing s.ctx.kind cs ·)
    -- (in a definition, `A NP $x$ is NAME provided COND.` names a notion: the forms of a
    -- definition before the reading as a claim with its condition first)
    let defFirst := if inDef && (postCondSent cs).isSome then define () else none
    match defFirst with
    | some d => some d
    | none =>
    -- (in the running text, a convention that binds letters: `Throughout, $K$ denotes a
    -- field.`, `We fix a group $G$.`, where the sentence has no other reading)
    let convention (_ : Unit) : Option Sent :=
      if s.ctx.kind != .text then none else do
        let (wide, body) ← match scopeLead cs with
          | some (w, r) => (conventionBody r).map fun b => (w, b)
          | none =>
            let lc : List Chunk := match cs with
              | .w w :: r => .w (lower w) :: r
              | _ => cs
            ((kw [w!"we", w!"fix"] lc).map fun r => (false, Chunk.w w!"fix" :: r)) <|>
            ((kw [w!"we", w!"let"] lc).map fun r => (false, Chunk.w w!"let" :: r)) <|>
            ((kw [w!"we", w!"consider"] lc).map fun r => (false, Chunk.w w!"fix" :: r)) <|>
            ((kw [w!"consider"] lc).map fun r => (false, Chunk.w w!"fix" :: r))
        -- `fix a NP $x$ and a NP $y$`: each of the noun phrases
        let rec parts : Nat → List Chunk → List Chunk → List (List Chunk)
          | 0, _, _ => []
          | _ + 1, [], acc => [acc.reverse]
          | f + 1, .w a :: .w b :: rest, acc =>
            if a == w!"and" && (b == w!"a" || b == w!"an") && !acc.isEmpty then acc.reverse :: parts f (.w b :: rest) []
            else parts f (.w b :: rest) (.w a :: acc)
          | f + 1, .p 44 :: .w a :: .w b :: rest, acc =>
            if a == w!"and" && (b == w!"a" || b == w!"an") && !acc.isEmpty then acc.reverse :: parts f (.w b :: rest) []
            else parts f (.w a :: .w b :: rest) (.p 44 :: acc)
          | f + 1, c :: rest, acc => parts f rest (c :: acc)
        let several : Option Sent := do
          let r ← kw [w!"fix"] body
          let ps := parts (r.length + 1) (r.dropLast) []
          if ps.length < 2 then none else
          let bs ← ps.mapM fun p => match sentence ([.w w!"fix"] ++ p ++ [.p 46]) with
            | some (.fix b [] _) => some b
            | _ => none
          some (.fixScope wide bs)
        match several with
        | some r => some r
        | none =>
        match sentence body with
        | some (.assumeAll bs []) => some (.fixScope wide bs)
        | some (.assume b) => some (.fixScope wide [b])
        | some (.fix b [] _) => some (.fixScope wide [b])
        | _ => none
    match (sentence cs).filter (!namesNothing s.ctx.kind cs ·) with
    | some (.notionSubject np) => (define ()).orElse fun _ => some (.notionSubject np)
    | none => (convention ()).orElse fun _ => define ()
    | r => r


/-- A bibliography at the end of a statement of a result or a proof is attribution. Only the
citation itself, or a complete parenthesis or comma clause naming it,
can be removed. In particular no condition or proof reason is removed. -/
def attribution (s : Sentence) : Option (List PTok × List Codes) := do
  if !(match s.ctx.kind with | .result env => env.take 3 != w!"def" | .proof => true | .text => false) then none
  let period :: rest := s.toks.reverse | none
  unless period.tok == .punct 46 do none
  let paren := rest.head?.any (fun p => p.tok == .punct 41)
  let rest := if paren then rest.drop 1 else rest
  let refs := rest.takeWhile fun p => match p.tok with | .ref .cite _ => true | _ => false
  if refs.isEmpty then none
  let keys := refs.reverse.flatMap fun p => match p.tok with
    | .ref .cite arg => (arg.splitOn 44).map fun key =>
      let space := fun c => c == 32 || c == 9 || c == 10
      ((key.dropWhile space).reverse.dropWhile space).reverse
    | _ => []
  if keys.isEmpty || keys.any (fun key => key.isEmpty || key.any (fun c => c ≤ 32 || [36, 92, 123, 125].contains c)) then none
  let before := rest.drop refs.length
  let see := before.head?.any fun p => match p.tok with
    | .word w => lower w == w!"see"
    | _ => false
  let body ← if paren then do
      let left :: r := (if see then before.drop 1 else before) | none
      unless left.tok == .punct 40 do none
      some r
    else if see then do
      let comma :: r := before.drop 1 | none
      unless comma.tok == .punct 44 do none
      some r
    else some before
  if body.any (fun p => match p.tok with | .ref .cite _ => true | _ => false) then none
  return ((period :: body).reverse, keys.eraseDups)

def parseSentence (s : Sentence) : Option Sent :=
  let r := match attribution s with
    | none => parsePlainSentence s
    | some (body, _) =>
      match parsePlainSentence { s with toks := body } with
      | some (.claims t bs cs) => some (.claims t bs cs)
      | _ => parsePlainSentence s
  -- (`Some element of $A$ is positive, so $A$ is not empty.` in a result: two statements, and none of them may be left out)
  match s.ctx.kind, r with
  | .result _, some (.claims .words _ _) => none
  | _, r => r

/-! ## Sentences of several parts

A sentence that no form reads as a whole may be several sentences in one. Each of the
following is read as the sentences it is made of, one after the other, and only if each
of them is read:

* parts joined by `, and` before a word that begins a definition (`let`, `set`, `put`,
  `define`, `we`, `write`, `denote`, `fix`): `Let $\mathcal C$ denote the set of
  copulas, and let DISPLAY denote …`. A binder at the start of the sentence (`For
  $x\in A$,`) is the binder of each part;
* a part after `, and` that is a formula continues the verb of the part before it:
  `For a NOUN $C$, we write $C^\top(u,v)\coloneqq C(v,u)$, and $h_C$ for the NAME of
  $C$.` is `… we write …` twice;
* `, where $S$ is the WORDS.` at the end: the notation `We write $S$ for the WORDS.`,
  made before the rest of the sentence;
* `We [further] consider WORDS of a NOUN $x$, DISPLAY`: the definitions of the display
  for every NOUN $x$, as `For a NOUN $x$, set DISPLAY`. The words name what is defined. -/

/-- The words that begin a definition. -/
def coordStarts : List Codes :=
  [w!"let", w!"set", w!"put", w!"define", w!"we", w!"write", w!"denote", w!"fix"]

/-- The verbs that a formula after `, and` continues. -/
def coordVerbs : List (List Codes) :=
  [[w!"we", w!"write"], [w!"let", w!"us", w!"write"], [w!"we", w!"set"], [w!"set"], [w!"let"],
   [w!"put"], [w!"we", w!"put"], [w!"define"], [w!"write"]]

/-- The lower-case word of a token of the sentence's own text. -/
def textWord (t : PTok) : Option Codes :=
  if t.math then none else match t.tok with
    | .word w => some (lower w)
    | _ => none

def isTextComma (t : PTok) : Bool := !t.math && t.tok == .punct 44

/-- A token that begins a formula or a display. -/
def opensMath (t : PTok) : Bool :=
  match t.tok with
  | .mopen => true
  | .begin e => Lex.wDisplayEnvs.contains e
  | _ => false

/-- Each token of a sentence with the token before it and the two after it. -/
def windows (prev : Option PTok) : List PTok → List (Option PTok × PTok × Option PTok × Option PTok)
  | [] => []
  | t :: rest => (prev, t, rest.head?, (rest.drop 1).head?) :: windows (some t) rest

/-- Split at the positions of `, and` that begin a part: before a word that begins a
definition, or before a formula. -/
def coordSegments (ts : List PTok) : List (List PTok) :=
  let cuts := (windows none ts).map fun (_, a, b, c) =>
    match b, c with
    | some b, some c =>
      isTextComma a && textWord b == some w!"and" && ((textWord c).any coordStarts.contains || opensMath c)
    | _, _ => false
  -- (the `and` after a cut is dropped with it)
  let (segs, cur, _) := (ts.zip cuts).foldl (fun (acc : List (List PTok) × List PTok × Bool) (t, cut) =>
      let (segs, cur, skip) := acc
      if cut then (cur.reverse :: segs, [], true)
      else if skip then (segs, cur, false)
      else (segs, t :: cur, false)) ([], [], false)
  (cur.reverse :: segs).reverse

/-- The binder at the start of a part (`For $x\in A$,`: up to the first comma of the
text), and the rest. -/
def leadingBinder (ts : List PTok) : List PTok × List PTok :=
  match ts.head? >>= textWord with
  | some w =>
    if w != w!"for" then ([], ts) else
    match ts.findIdx? isTextComma with
    | some k => (ts.take (k + 1), ts.drop (k + 1))
    | none => ([], ts)
  | none => ([], ts)

/-- The verb before the first formula of a part (`we write`, `set`, `let`), if it is one
that a later formula may continue. -/
def leadingVerb (ts : List PTok) : List PTok :=
  let ws := ts.takeWhile fun t => (textWord t).isSome
  if coordVerbs.contains (ws.filterMap textWord) && (ts.drop ws.length).head?.any opensMath then ws else []

/-- `, where $S$ is the WORDS` at the end of the sentence (before its period): the rest
of the sentence and the notation `We write $S$ for the WORDS.` -/
def whereNotation (ts : List PTok) : Option (List PTok × List PTok) := do
  -- the end of a display whose last token is a comma
  let displayComma (prev : Option PTok) (a : PTok) : Bool :=
    (match a.tok with | .finish e => Lex.wDisplayEnvs.contains e | _ => false) &&
      prev.any fun b => b.tok == .punct 44 || b.tok == .msym 44
  -- the last comma of the text that is followed by `where` and a formula (or the comma
  -- that ends a display before them)
  let hits := ((windows none ts).zipIdx.filter fun ((prev, a, b, c), _) =>
      match b, c with
      | some b, some c => (isTextComma a || displayComma prev a) && textWord b == some w!"where" && c.tok == .mopen
      | _, _ => false)
  let ((prev, a, _, _), k) ← hits.getLast?
  let tail := ts.drop (k + 2)
  -- the formula, then `is the|a|an WORDS.`
  let fm := tail.takeWhile fun t => t.math
  let rest := tail.drop fm.length
  -- (the name may contain formulas: `the binomial distribution with parameters $n$ and $p$`)
  match rest.getLast? with
  | some p =>
    let name := rest.dropLast
    let words := name.filterMap textWord
    let d := (words[1]?).getD []
    if fm.isEmpty || words.length < 3 || (name.head? >>= textWord) != some w!"is" ||
      !(d == w!"the" || d == w!"a" || d == w!"an") || p.tok != .punct 46 || p.math then none else
    let nt := [⟨.word w!"we", a.pos, false⟩, ⟨.word w!"write", a.pos, false⟩] ++ fm ++
      [⟨.word w!"for", a.pos, false⟩] ++ (name.drop 1) ++ [p]
    -- (the rest ends with a period: in its display, if a display ended with the comma)
    let rest := match prev with
      | some b => if displayComma prev a then ts.take (k - 1) ++ [{ b with tok := .msym 46 }, a]
        else ts.take k ++ [⟨.punct 46, a.pos, false⟩]
      | none => ts.take k ++ [⟨.punct 46, a.pos, false⟩]
    some (rest, nt)
  | none => none

/-- `We [further|also] consider WORDS of a|an NP, DISPLAY …` as `For a|an NP, set DISPLAY …`
(the noun phrase `NP` with its variable, `a copula $C$`, `a distribution $\nu$ on
$\mathbb N_0$`, ends at the comma before the display). -/
def considerAsSet (ts : List PTok) : Option (List PTok) := do
  let ws := ts.takeWhile fun t => (textWord t).isSome
  let words := ws.filterMap textWord
  let start ← if words.head? != some w!"we" then none
    else if words[1]? == some w!"consider" then some 2
    else if (words[1]? == some w!"further" || words[1]? == some w!"also") && words[2]? == some w!"consider" then some 3
    else none
  -- the last `of a|an` among the words, then the noun phrase up to a comma before a display
  let k ← (List.range ws.length).reverse.find? fun i =>
    i ≥ start && words[i]? == some w!"of" && (words[i + 1]? == some w!"a" || words[i + 1]? == some w!"an")
  let after := ts.drop (k + 1)
  let hit ← ((windows none after).zipIdx.find? fun ((_, a, b, _), _) =>
    isTextComma a && b.any opensMath)
  let j := hit.2
  let np := after.take j
  let c ← after[j]?
  if !(np.any fun t => t.math) then none else
  let pos := (ts.head?.map (·.pos)).getD 0
  some ([⟨.word w!"for", pos, false⟩] ++ np ++ [c, ⟨.word w!"set", c.pos, false⟩] ++ after.drop (j + 1))

/-- The words that join a consequence to a claim in one sentence (`; in particular,`,
`, so that`, `, hence`, `and hence`), and the marker that begins the consequence as a
sentence of its own. (`so that` stays only after a comma, `Notation.soThat`; elsewhere it is read as
`such that`. After a comma and a claim, `such that` is `so that`, `partsOfAt`.) -/
def consequenceWords : List (List Codes × List Codes) :=
  [([w!"in", w!"particular"], [w!"in", w!"particular"]), ([w!"hence"], [w!"hence"]), ([w!"thus"], [w!"thus"]),
   ([w!"consequently"], [w!"consequently"]), ([w!"therefore"], [w!"therefore"]), ([w!"so", w!"that"], [w!"hence"]),
   ([w!"such", w!"that"], [w!"hence"]), ([w!"so"], [w!"hence"])]

/-- Whether the text says `such that`. -/
def saysSuchThat : List PTok → Bool
  | [] => false
  | t :: r => (textWord t == some w!"such" && (r.head? >>= textWord) == some w!"that") || saysSuchThat r

/-- `CLAIM; in particular, CLAIM'` (`, so that`, `, hence`, `; consequently,`, `, and thus`,
`and hence`, also after a display that ends with `,` or `;`): the claim, and then the
consequence as the next sentence, `In particular, CLAIM'.`. A binder or a condition that opens
the sentence (`For $x\in A$,`, `If $n$ is odd, then`) opens the consequence too. No split where
it is not clear whether a condition is one of the consequence: after `If A, B` without `then`,
and after a claim with its condition at the end (`A if B, and hence C`; `A if and only if B; in
particular, C` is clear with its semicolon). A contradiction before the link refutes the condition,
and the consequence is said without it (`If $x>1$, then $x^2>1$, a contradiction, so $x\le1$.`). The
first such place splits. The flag: the words were `such that`. -/
def consequenceSplit (ts : List PTok) : Option (List PTok × List PTok × Bool) := do
  let displayPunct (prev : Option PTok) (a : PTok) : Bool :=
    (match a.tok with | .finish e => Lex.wDisplayEnvs.contains e | _ => false) &&
      prev.any fun b => b.tok == .punct 44 || b.tok == .msym 44 || b.tok == .punct 59 || b.tok == .msym 59
  -- (the words after position `i`: up to five, to match the connectives)
  let wordsAt (i : Nat) : List Codes := ((ts.drop i).take 5).map fun t => (textWord t).getD []
  let connective (i : Nat) : Option (Nat × List Codes × Bool) :=
    let ws := wordsAt i
    let (skip, ws) := if ws.head? == some w!"and" then (1, ws.drop 1) else (0, ws)
    consequenceWords.findSome? fun (m, out) =>
      let such := m == [w!"such", w!"that"]
      -- (`such that $A$ and such that $B$`, `such that $A$ and, moreover, such that $B$`: one more condition on the object of the first, and no consequence)
      let condition := (skip == 1 && (such || m == [w!"so", w!"that"])) || (such && saysSuchThat (ts.take i))
      if ws.take m.length == m && !(m == [w!"so"] && ws[1]? == some w!"on") && !condition then
        some (skip + m.length, out, such)
      else none
  -- the place: a `;` or `,` of the text (or the end of a display after one), or `and`
  -- without a comma, then a connective
  let hit ← ((windows none ts).zipIdx.findSome? fun ((prev, a, _, _), k) =>
    if isTextComma a || (!a.math && a.tok == .punct 59) || displayPunct prev a then
      (connective (k + 1)).map fun (n, out, such) => (k, k + 1 + n, out, displayPunct prev a, prev, such)
    else if textWord a == some w!"and" && k > 0 && !(prev.any isTextComma) then
      (connective k).bind fun (n, out, such) => if n < 2 then none else some (k, k + n, out, false, none, such)
    else none)
  let (k, after, out, display, prev, such) := hit
  let a ← ts[k]?
  let pos := a.pos
  -- the claim, with its period (in its display, if the display ended with the comma)
  let first : List PTok :=
    if display then
      match prev with
      | some b => ts.take (k - 1) ++ [{ b with tok := .msym 46 }, a]
      | none => ts.take k ++ [⟨.punct 46, pos, false⟩]
    else ts.take k ++ [⟨.punct 46, pos, false⟩]
  let rest := ts.drop after
  let rest := match rest with
    | c :: r => if isTextComma c then r else rest
    | [] => []
  if rest.length < 2 || first.length < 3 then none
  -- (`Then for all $x>1$, $A$, hence $B$.`: the range behind `Then`)
  let lead : Nat := match ts with
    | a :: b :: _ => if (textWord a).any [w!"then", w!"moreover", w!"furthermore", w!"further", w!"also", w!"hence", w!"thus", w!"therefore", w!"consequently", w!"finally",
        w!"now", w!"clearly", w!"and", w!"but", w!"so"].contains then (if isTextComma b then 2 else 1) else 0
    | _ => 0
  let lead : Nat := if (leadingBinder (ts.drop lead)).1.isEmpty then 0 else lead
  let (binder, claim) := leadingBinder (ts.drop lead)
  let claim := claim.take (k - lead - binder.length)
  let cond ← if (claim.head? >>= textWord) == some w!"if" then
      ((List.range claim.length).find? fun i => (claim[i]? >>= textWord) == some w!"then").map fun i => claim.take (i + 1)
    else some []
  let words := (claim.drop cond.length).filterMap textWord
  let ifs := words.count w!"if"
  let semicolon := !a.math && a.tok == .punct 59
  if words.any [w!"iff", w!"when", w!"whenever", w!"provided", w!"unless"].contains ||
    !(if semicolon then ifs == 2 * words.count w!"only" else ifs == 0) then none
  let marker : List PTok := out.map (fun w => ⟨.word w, pos, false⟩) ++ [⟨.punct 44, pos, false⟩]
  let before := ts.take k
  let refuted : Bool := contradictionEnds.any fun ws =>
    let j := before.length - ws.length
    ws.length + 1 < before.length && (before.drop j).map textWord == ws.map some && match before[j - 1]? with
      | some a => isTextComma a || displayPunct before[j - 2]? a
      | none => false
  some (first, marker ++ (if refuted then [] else binder ++ cond) ++ rest, such)

/-- The letters that the phrases of a sentence introduce behind `all`, `every`, `some`, `no` and `a`: `x` and `y` in `for all real numbers $x$ and $y$`, `n` in
`every integer $n>2$`, none in `a divisor of $n$`. -/
def phraseObjects (ts : List PTok) : List Codes := match chunks (ts.length + 1) ts [] with
  | none => []
  | some cs =>
    -- (the place: `1` behind such a word, `2` behind a formula of the phrase, `3` where another letter of it may follow)
    let next : List Chunk := cs.drop 2 ++ [.p 46, .p 46]
    ((cs.zip next).foldl (fun (acc : Nat × List Codes) (ch, after) => match ch with
      | .w w =>
        let w := lower w
        (if [w!"all", w!"every", w!"each", w!"any", w!"some", w!"no", w!"a", w!"an"].contains w then 1 else if w == w!"and" then (if acc.1 == 2 then 3 else acc.1)
          else if acc.1 == 1 && !objectWord w then 1 else 0, acc.2)
      | .p 45 => acc
      -- (`$x$, $y$ and $z$`, and not `for all $x$, $f(x)>0$`)
      | .p 44 => (if acc.1 == 2 && (match after with | .p 44 => true | .w w => w == w!"and" | _ => false) then 3 else 0, acc.2)
      | .m ts => if acc.1 != 1 && acc.1 != 3 then (0, acc.2) else
        (2, if (ts.dropWhile fun t => (Math.relOf t).isNone && t != .sym 40).head? == some (.sym 40) && ts.head? != some (.sym 40) then acc.2 else acc.2 ++ headNames ts)
      | _ => (0, acc.2)) (0, [])).2.eraseDups

/-- `CLAIM, where $f$ is a NP.`, `…, where $f$ and $g$ are NPS.` at the end of a sentence of a
result: the binder `Let $f$ be a NP.`, then the rest of the sentence. The letters of the
formulas before `is` are new (`Doc` refuses a letter that is bound), and not those of a phrase in the sentence (`… for every $x$, where $x$ is an integer`,
`Natural.ownWhereStep`). -/
def whereBinder (ts : List PTok) : Option (List PTok × List PTok) := do
  let displayComma (prev : Option PTok) (a : PTok) : Bool :=
    (match a.tok with | .finish e => Lex.wDisplayEnvs.contains e | _ => false) &&
      prev.any fun b => b.tok == .punct 44 || b.tok == .msym 44
  let hits := ((windows none ts).zipIdx.filter fun ((prev, a, b, c), _) =>
      match b, c with
      | some b, some c => (isTextComma a || displayComma prev a) && textWord b == some w!"where" && c.tok == .mopen
      | _, _ => false)
  let ((prev, a, _, _), k) ← hits.getLast?
  let tail := ts.drop (k + 2)
  -- the formulas, joined by `and` and commas, then `is a|an` or `are`
  let subj := tail.takeWhile fun t => t.math || isTextComma t || textWord t == some w!"and"
  let rest := tail.drop subj.length
  let verb ← rest.head? >>= textWord
  let np := rest.drop 1
  let det := (np.head? >>= textWord).getD []
  if subj.isEmpty || subj.getLast?.any (fun t => !t.math) then none
  if !((verb == w!"is" && (det == w!"a" || det == w!"an")) || (verb == w!"are" && (np.head? >>= textWord).isSome)) then none
  let last ← np.getLast?
  if last.tok != .punct 46 || last.math || np.length < 2 then none
  -- (`… for all $n\ge1$ and $a_0=5$, where $(a_n)$ is a sequence`: a term of the sequence introduces no letter)
  let ofSequence (ts : List MTok) : Bool := ts.head? == some (.sym 40) && ts.contains (.sym 95) && !ts.contains (.sym 44)
  let named : List Codes := ((chunks (subj.length + 1) subj []).getD []).flatMap fun (ch : Chunk) => match ch with | .m ts => if ofSequence ts then [] else headNames ts | _ => []
  if (phraseObjects (ts.take k)).any named.contains then none
  let letP : List PTok := [⟨.word w!"let", a.pos, false⟩] ++ subj ++ [⟨.word w!"be", a.pos, false⟩] ++ np
  -- (the rest ends with a period: in its display, if a display ended with the comma)
  let main := match prev with
    | some b => if displayComma prev a then ts.take (k - 1) ++ [{ b with tok := .msym 46 }, a]
      else ts.take k ++ [⟨.punct 46, a.pos, false⟩]
    | none => ts.take k ++ [⟨.punct 46, a.pos, false⟩]
  some (letP, main)

/-- The letters that a trailing `, where $f$ is a NP` binds (`whereBinder`): the letters of
its formulas before `\colon`, `:` or `\in` (none of a `Let` sentence, which reads its
where-clause itself). -/
def whereLetters (ts : List PTok) : List Codes :=
  if (ts.head? >>= textWord) == some w!"let" then [] else
  match whereBinder ts with
  | none => []
  | some (letP, _) =>
    let body := (letP.drop 1).takeWhile fun t => textWord t != some w!"be"
    let (_, out) := body.foldl (fun (on, acc) t =>
      match t.tok with
      | .mopen => (true, acc)
      | .mclose => (true, acc)
      | .cmd n => if n == w!"colon" || n == w!"in" then (false, acc) else (on, if on && isLetterName n then acc ++ [Math.cmdKey n] else acc)
      | .msym 58 => (false, acc)
      | .msym 44 => (true, acc)
      | .mvar c => (on, if on then acc ++ [[c]] else acc)
      | _ => (on, acc)) (true, ([] : List Codes))
    out

/-- The letters that the definitions of a trailing `, where $y=e$ [and $z\coloneqq e'$]`
define: the letter before `=` or `\coloneqq` (or before the parenthesis of `$f(x)=e$`). -/
def whereDefLetters (ts : List PTok) : List Codes :=
  let hits := (windows none ts).zipIdx.filter fun ((_, a, b, c), _) =>
    match b, c with
    | some b, some c => isTextComma a && textWord b == some w!"where" && c.tok == .mopen
    | _, _ => false
  match hits.getLast? with
  | none => []
  | some (_, k) =>
    let rec go : Nat → List PTok → List Codes
      | 0, _ => []
      | f + 1, t :: v :: n :: rest =>
        let name : Option Codes := match v.tok with | .mvar c => some [c] | .cmd g => if isLetterName g then some (Math.cmdKey g) else none | _ => none
        match t.tok, name with
        | .mopen, some key =>
          let defines := n.tok == .msym 61 || n.tok == .cmd w!"coloneqq" || n.tok == .msym 40
          -- (after the formula, `,` and `and` before the next one)
          let after := (rest.dropWhile (·.tok != .mclose)).drop 1
          let next := after.dropWhile fun w => textWord w == some w!"and" || isTextComma w
          (if defines then [key] else []) ++ (if next.length < after.length then go f next else [])
        | _, _ => []
      | _, _ => []
    go 8 (ts.drop (k + 2))

/-- Words that pick one object among all those that the words behind them describe. -/
def superlatives : List Codes := [w!"least", w!"smallest", w!"minimal", w!"lowest", w!"shortest", w!"largest", w!"greatest", w!"biggest",
  w!"maximal", w!"highest", w!"longest", w!"first", w!"last", w!"only", w!"unique"]

/-- Words before a formula that belongs to them: `divisor of $n$`, `integer greater than $n$`, `group of order $n$`. Behind any other word a
formula names the object, `integer $n$`. -/
def complementWords : List Codes := [w!"of", w!"in", w!"on", w!"at", w!"over", w!"from", w!"to", w!"into", w!"onto", w!"than", w!"by", w!"with", w!"modulo",
  w!"between", w!"and", w!"or", w!"not", w!"least", w!"most", w!"above", w!"below", w!"under", w!"near", w!"around", w!"about", w!"through", w!"containing",
  w!"dividing", w!"exceeding", w!"generating", w!"order", w!"degree", w!"dimension", w!"length", w!"size", w!"characteristic", w!"index", w!"rank",
  w!"level", w!"weight", w!"genus", w!"cardinality", w!"radius", w!"exponent"]

/-- Whether a formula says something of its letters (`x\in A`, `n>3`). -/
def saysOf (ts : List PTok) : Bool := ts.any fun t => match t.tok with
  | .msym c => c == 60 || c == 61 || c == 62
  | .cmd c => [w!"in", w!"ni", w!"le", w!"leq", w!"leqslant", w!"ge", w!"geq", w!"geqslant", w!"lt", w!"gt", w!"ne", w!"neq", w!"subseteq", w!"subset",
      w!"subsetneq", w!"mid", w!"colon"].contains c
  | _ => false

/-- The last phrase with an article that a sentence introduces an object with (`be the …`, `denote a …`, `$p$ the …`), from its article on. `none`:
another object stands behind it (`and let $y\in X$`, `and $y\in X$`). -/
def lastIntroduced : Bool → List PTok → Option (List PTok) → Option (List PTok)
  | _, [], acc => acc
  | opens, t :: ts, acc =>
    let w := textWord t
    let more : Bool := (w == some w!"and" || isTextComma t) && (match ts with
      | m :: r => m.tok == .mopen && saysOf (r.takeWhile (·.tok != .mclose))
      | [] => false)
    let acc := if w == some w!"let" || more then none
      else if opens && (w == some w!"the" || w == some w!"a" || w == some w!"an") then some (t :: ts) else acc
    lastIntroduced (t.tok == .mclose || [some w!"be", some w!"denote", some w!"denotes", some w!"is", some w!"are", some w!"as"].contains w) ts acc

/-- Whether the words name several objects behind an `of`: `of primes`, `of all $x\in A$`. Not `of two sets $A$ and $B$`. -/
def ofMany : List PTok → Bool
  | [] => false
  | t :: ts =>
    let rest := ts.dropWhile fun u => [some w!"all", some w!"the", some w!"those"].contains (textWord u)
    let here : Bool := textWord t == some w!"of" && (match rest with
      | u :: r => if u.tok == .mopen then saysOf (r.takeWhile (·.tok != .mclose)) else
        let ws := (rest.takeWhile fun v => (textWord v).any (!complementWords.contains ·)).filterMap textWord
        !(ws.head?.any [w!"two", w!"three", w!"four", w!"five", w!"six"].contains) && ws.getLast?.any pluralWord
      | [] => false)
    here || ofMany ts

/-- The letters of the formulas that belong to the words before them, `n` of `divisor of $n$`. -/
def complementLetters : Option Codes → Option Bool → List PTok → List Codes
  | _, _, [] => []
  | last, inside, t :: ts =>
    if t.tok == .mopen then complementLetters last (some (last.any complementWords.contains && !saysOf (ts.takeWhile (·.tok != .mclose)))) ts
    else if t.tok == .mclose then complementLetters none none ts
    else match inside with
      | some b => (if b then (match t.tok with | .mvar c => [[c]] | .cmd c => if isLetterName c then [Math.cmdKey c] else [] | _ => []) else []) ++
          complementLetters last inside ts
      | none => complementLetters (textWord t) none ts

/-- Whether the words end inside the condition of a description: behind `$m$ is the smallest integer $k$ for which there is a prime $p$`, a
condition goes on, and what follows belongs to it. The state: 0 outside a description, 1 behind `the smallest …`, `the only …`, `the number of …`,
`the set of …`, 2 in its condition, which ends at a comma of the text. -/
def conditionOpen : Nat → Bool → List PTok → Bool
  | s, _, [] => s == 2
  | s, opens, t :: ts =>
    let w := textWord t
    let next := ts.head? >>= textWord
    let phrase : Bool := opens && w == some w!"the" && (next.any superlatives.contains ||
      (next.any [w!"number", w!"set"].contains && (ts[1]? >>= textWord) == some w!"of"))
    let link : Bool := w.any [w!"with", w!"satisfying", w!"such", w!"so", w!"which", w!"that", w!"whose"].contains
    let s := if w == some w!"let" || isTextComma t then 0 else if s != 2 && phrase then 1 else if s == 1 && link then 2 else s
    conditionOpen s (t.tok == .mclose || w.any [w!"be", w!"denote", w!"denotes", w!"is", w!"are", w!"as", w!"for"].contains) ts

/-- The letter that the last description of the words gives its objects, `k` of `$m$ is the smallest integer $k$ with $k>3$`. Not a letter that belongs
to a word, `n` of `the smallest divisor of $n$`. `look`: in the noun phrase of a description; `inside`: in a formula; `last`: the word before (`[]` for a
formula); `k`: the letter so far. -/
def describedLetter (look inside : Bool) (last k : Option Codes) : List PTok → Option Codes
  | [] => k
  | t :: ts =>
    if inside then describedLetter look (t.tok != .mclose) last k ts
    else if t.tok == .mopen then
      if look && !last.any complementWords.contains then
        describedLetter false true (some []) (match ts with
          | u :: _ => (match u.tok with
            | .mvar c => some [c]
            | .cmd c => if isLetterName c then some (Math.cmdKey c) else none
            | _ => none)
          | [] => none) ts
      else describedLetter look true (some []) k ts
    else match textWord t with
      | none => describedLetter look false none k ts
      | some w =>
        let next := ts.head? >>= textWord
        let phrase : Bool := w == w!"the" && last.any [[], w!"be", w!"denote", w!"denotes", w!"is", w!"are", w!"as", w!"for"].contains &&
          (next.any superlatives.contains || next.any [w!"number", w!"set"].contains)
        if w == w!"let" then describedLetter false false (some w) none ts
        else if phrase then describedLetter true false (some w) none ts
        else describedLetter (look && ![w!"with", w!"satisfying", w!"such", w!"so", w!"for", w!"which", w!"that", w!"whose", w!"where"].contains w) false
          (if w == w!"of" && last.any [w!"number", w!"set"].contains then none else some w) k ts

/-- Whether a part that begins with a formula says something of the letter of the description before it: `, and $k^2\ne25$` behind `the smallest integer
$k$ with $k>3$`. Then it is no part of its own: no other words know this letter. -/
def ofDescribed (before part : List PTok) : Bool :=
  part.head?.any opensMath && (describedLetter false false none none before).any fun k =>
    (part.takeWhile (·.tok != .mclose)).any fun t => match t.tok with
      | .mvar c => k == [c]
      | .cmd c => k == 92 :: c
      | _ => false

/-- Whether the condition `cond` behind the words `pre` says which objects the last phrase of `pre` ranges over: behind `the smallest positive integer`,
`the number of primes $p$`, `the set of integers`. It belongs to the phrase, and is no assumption of its own; a condition about the letters that the phrase
takes from elsewhere is one (`the smallest divisor of $n$ with $n>1$`). -/
def restricts (pre cond : List PTok) : Bool := conditionOpen 0 false pre || match lastIntroduced false pre none with
  | some (d :: np) =>
    let front := np.takeWhile fun t => (textWord t).any (· != w!"of")
    textWord d == some w!"the" && (front.any (fun t => (textWord t).any superlatives.contains) || ofMany np) &&
      (let given := complementLetters none none np
       let own := cond.filterMap fun t => if !t.math then none else match t.tok with
         | .mvar c => some [c]
         | .cmd c => if isLetterName c then some (Math.cmdKey c) else none
         | _ => none
       own.isEmpty || !own.all given.contains)
  | _ => false

/-- Names of functions, where a formula has them without their backslash, `$sin x>0$`. -/
def bareFunctions : List Codes := [w!"sin", w!"cos", w!"tan", w!"cot", w!"sec", w!"csc", w!"arcsin", w!"arccos", w!"arctan", w!"sinh", w!"cosh", w!"tanh", w!"log", w!"exp", w!"lim",
  w!"limsup", w!"liminf", w!"max", w!"min", w!"sup", w!"inf", w!"argmax", w!"argmin", w!"det", w!"dim", w!"ker", w!"deg", w!"gcd", w!"lcm", w!"arg", w!"mod", w!"sgn", w!"sign", w!"rank"]

/-- Whether the condition `cond` behind the words `pre` of a `Let` names a letter that a quantifier inside these words introduces: `$x>1$` behind `Let $f$ be a function with $f(x)>0$ for all
real numbers $x$ such that`. It says which numbers `$x$` ranges over, and is no assumption of its own about another `$x$`. Not a letter of the object that the sentence introduces. -/
def aboutRange (pre cond : List PTok) : Bool :=
  let is (ws : List Codes) (t : PTok) : Bool := (textWord t).any ws.contains
  let letters (ts : List PTok) : List Codes := ts.filterMap fun t => if !t.math then none else match t.tok with
    | .mvar c => some [c]
    | .cmd c => if isLetterName c then some (Math.cmdKey c) else none
    | _ => none
  let front := pre.takeWhile fun t => !is [w!"be", w!"with", w!"such", w!"satisfying", w!"for", w!"where", w!"whose"] t
  let ranged := letters ((pre.drop front.length).dropWhile fun t => !is [w!"for", w!"every", w!"each", w!"all", w!"any", w!"some", w!"no", w!"whenever", w!"there"] t)
  (letters cond).any fun v => ranged.contains v && !(letters front).contains v

/-- The letters that the last description of a sentence has for its objects, `x` of `the set of all real numbers $x$ with $x>1$`. Nothing outside of the
description names them. -/
def describedLetters (pre : List PTok) : List Codes :=
  let rec go : Nat → Option Codes → List PTok → List Codes
    | 0, _, _ | _, _, [] => []
    | n + 1, last, t :: ts =>
      if [some w!"such", some w!"with", some w!"satisfying", some w!"for"].contains (textWord t) then [] else
      if t.tok != .mopen then go n (textWord t) ts else
      let body := ts.takeWhile (·.tok != .mclose)
      if last.any complementWords.contains then go n none (ts.drop (body.length + 1)) else
        (body.takeWhile fun u => u.tok != .cmd w!"in" && !saysOf [u]).filterMap fun u => match u.tok with
          | .mvar c => some [c]
          | .cmd c => if isLetterName c then some (Math.cmdKey c) else none
          | _ => none
  match lastIntroduced false pre none with
  | some (d :: np) =>
    let front := np.takeWhile fun t => (textWord t).any (· != w!"of")
    if textWord d == some w!"the" && (front.any (fun t => (textWord t).any superlatives.contains) || ofMany np) then go np.length (some w!"the") np else []
  | _ => []

/-- Whether the phrase `np` speaks of an object without a letter that it leaves open, `a cell` in `the boundary of a cell of $K$`; not `the center of a group $G$`. -/
def unnamedInside (np : List PTok) : Bool :=
  let is (ws : List Codes) (t : PTok) : Bool := (textWord t).any ws.contains
  let own := np.takeWhile fun t => !is [w!"with", w!"such", w!"satisfying", w!"that", w!"which", w!"whose", w!"where", w!"for"] t
  let sets : Bool := ((own.drop 1).head?).any (is [w!"set", w!"class", w!"family", w!"collection"])
  !sets && (List.range own.length).any fun i => (own[i]?).any (is [w!"a", w!"an", w!"some", w!"any"]) &&
    match (own.drop (i + 1)).dropWhile fun t => (textWord t).any fun w => !complementWords.contains w with
    | t :: _ => t.tok != .mopen
    | [] => true

/-- Whether the words behind the last `be` or `denote` of `pre` say which object it is that they introduce: `let $H$ be the center of $G$`, `let $n$ be its order`.
A clause behind the comma after them is a remark about the object, and no condition on it. -/
def determinedLast (pre : List PTok) : Bool :=
  let opens (t : PTok) : Bool := [some w!"be", some w!"denote", some w!"denotes"].contains (textWord t)
  let np := (pre.reverse.takeWhile (!opens ·)).reverse
  np.length < pre.length && (np.head? >>= textWord).any [w!"the", w!"its", w!"their"].contains && !unnamedInside np

/-- Whether the words behind `whose` can be about the noun before `of` as well as about the noun behind it: `a subgroup of a group $G$ whose order is $4$`, `an element of
a group $G$ whose order is $4$`. `front`: the words before the formula `$G$`; `said`: the first word behind `whose`. The two nouns: `subgroup` and `group`. -/
def twoOwners (front : List PTok) (said : Option Codes) : Option (Codes × Codes) := do
  let back := front.reverse
  let noun ← back.head? >>= textWord
  let words := back.takeWhile fun t => !(textWord t).any [w!"a", w!"an", w!"the", w!"be", w!"let", w!"is"].contains
  let art ← (back[words.length]?) >>= textWord
  let of_ ← (back[words.length + 1]?) >>= textWord
  let outer ← (back[words.length + 2]?) >>= textWord
  if (art == w!"a" || art == w!"an") && (of_ == w!"of" || of_ == w!"in") && (outer == w!"sub" ++ noun || (outer == w!"element" && noun == w!"group" && said == some w!"order")) then
    some (outer, noun) else none

/-- The object that the words behind `whose` are about, where the formula `m` stands before `whose` and the words `front` before it: the one that `m` names, `a group $G$
whose order is …`. Behind `of`, `in`, `than`, … the formula belongs to the noun before it, and the words are about the object of this noun: `$H$` in `a subgroup $H$ of $G$
whose …`, and the `subject` of the sentence in `Let $H$ be a subgroup of $G$ whose …`. `none`: another noun stands between them, `an element of the center of $G$ whose …`,
or there are two that the words can be about (`twoOwners`). -/
def whoseOwner (front m : List PTok) (said : Option Codes) (subject : Option (List PTok)) : Option (List PTok) :=
  let is (ws : List Codes) (t : PTok) : Bool := (textWord t).any ws.contains
  let back := front.reverse
  if !back.head?.any (is complementWords) then if (twoOwners front said).isSome then none else some m else
  let words := (back.takeWhile fun t => !is [w!"a", w!"an", w!"the", w!"be", w!"let", w!"is"] t).reverse
  let own : Option (List PTok) := (List.range words.length).findSome? fun i => do
    let t ← words[i]?
    let w ← (if i == 0 then none else words[i - 1]?) >>= textWord
    if t.tok != Tok.mopen || complementWords.contains w then none
    let n := ((words.drop i).takeWhile (·.tok != Tok.mclose)).length + 1
    if (words[i + n]?).any (·.tok == .punct 45) then none else some ((words.drop i).take n)
  let rest := back.drop words.length
  own <|> if rest.head?.any (is [w!"be"]) || (rest[1]?).any (is [w!"be"]) then subject else none

/-- The sentences that a sentence of several parts is made of, if each of them is read
(see above). -/
def partsOfAt : Nat → Sentence → Option (List Sentence)
  | fuel, s => do
  let parses (ts : List PTok) : Bool := (parseSentence { s with toks := ts }).isSome
  -- (a part that is a sentence, or, with fuel left, the sentences it is made of)
  let accept (ts : List PTok) : Option (List (List PTok)) :=
    if parses ts then some [ts] else
    match fuel with
    | 0 => none
    | f + 1 => (partsOfAt f { s with toks := ts }).map (·.map (·.toks))
  -- `CLAIM; in particular, CLAIM'.`: the claim, then the consequence (`consequenceSplit`)
  let consequence : Option (List (List PTok)) := do
    let (p1, p2, such) ← consequenceSplit s.toks
    -- (`, such that` only after a claim: `Let $n$ be an integer, such that …` binds)
    if such then
      match parseSentence { s with toks := p1 } with
      | some (.claims ..) => pure ()
      | _ => none
    let a1 ← accept p1
    let a2 ← accept p2
    some (a1 ++ a2)
  if let some ps := consequence then return ps.map fun ts => { s with toks := ts }
  -- `Let $(a_n)$ be a sequence such that $\sum a_n$ converges.`: the binder, then the
  -- hypothesis `Suppose that $\sum a_n$ converges.` (a condition that is a clause)
  let suchThat : Option (List (List PTok)) := do
    if (s.toks.head? >>= textWord) != some w!"let" then none
    let k ← (List.range s.toks.length).find? fun i =>
      (s.toks[i]? >>= textWord) == some w!"such" && (s.toks[i + 1]? >>= textWord) == some w!"that"
    let pos := (s.toks[k]?.map (·.pos)).getD 0
    let pre := (s.toks.take k).reverse.dropWhile isTextComma |>.reverse
    let p1 := pre ++ [⟨.punct 46, pos, false⟩]
    let p2 := [⟨.word w!"suppose", pos, false⟩, ⟨.word w!"that", pos, false⟩] ++ s.toks.drop (k + 2)
    if !restricts pre (s.toks.drop (k + 2)) && !aboutRange pre (s.toks.drop (k + 2)) && parses p1 && parses p2 then some [p1, p2] else none
  -- `Let $(a_n)$ and $(b_n)$ be sequences of real numbers with $0\le a_n\le b_n$ for all $n$.`:
  -- the binder, then the hypothesis `Suppose that $0\le a_n\le b_n$ for all $n$.` (a
  -- condition of all of them, with its own quantifier)
  let withAll : Option (List (List PTok)) := do
    if (s.toks.head? >>= textWord) != some w!"let" then none
    -- (`with`, a formula, then `for all`, `for every`, `for each`)
    let k ← (List.range s.toks.length).find? fun i =>
      (s.toks[i]? >>= textWord) == some w!"with" &&
      (match s.toks[i + 1]? with | some t => t.math | none => false) &&
      (let j := i + 1 + ((s.toks.drop (i + 1)).takeWhile (·.math)).length
       (s.toks[j]? >>= textWord) == some w!"for" &&
       ((s.toks[j + 1]? >>= textWord) == some w!"all" || (s.toks[j + 1]? >>= textWord) == some w!"every" ||
         (s.toks[j + 1]? >>= textWord) == some w!"each"))
    let pos := (s.toks[k]?.map (·.pos)).getD 0
    let pre := s.toks.take k
    let p1 := pre ++ [⟨.punct 46, pos, false⟩]
    let p2 := [⟨.word w!"suppose", pos, false⟩, ⟨.word w!"that", pos, false⟩] ++ s.toks.drop (k + 1)
    if !restricts pre (s.toks.drop (k + 1)) && parses p1 && parses p2 then some [p1, p2] else none
  if let some ps := suchThat <|> withAll then return ps.map fun ts => { s with toks := ts }
  -- `Let $V$ be a vector space, let $v_1,\ldots,v_n\in V$, and suppose that CLAUSE.`: the
  -- binders, then the hypothesis `Suppose that CLAUSE.` (`assume`, with or without `that`)
  let andSuppose : Option (List (List PTok)) := do
    if (s.toks.head? >>= textWord) != some w!"let" then none
    let k ← (List.range s.toks.length).find? fun i =>
      (s.toks[i]? >>= textWord) == some w!"and" &&
        ((s.toks[i + 1]? >>= textWord) == some w!"suppose" || (s.toks[i + 1]? >>= textWord) == some w!"assume")
    let pos := (s.toks[k]?.map (·.pos)).getD 0
    let pre := (s.toks.take k).reverse.dropWhile isTextComma |>.reverse
    let p1 := pre ++ [⟨.punct 46, pos, false⟩]
    let p2 := s.toks.drop (k + 1)
    if parses p1 && parses p2 then some [p1, p2] else none
  if let some ps := andSuppose then return ps.map fun ts => { s with toks := ts }
  -- `Let $f\colon[a,b]\to\mathbb{R}$ be continuous on $[a,b]$ and differentiable on $(a,b)$.`,
  -- `… be continuous at $0$`: the map, then the hypothesis `Suppose that $f$ is continuous on
  -- $[a,b]$ and …`
  let sigOn : Option (List (List PTok)) := do
    if (s.toks.head? >>= textWord) != some w!"let" then none
    -- (the signature after a `let`, the first or a later one: `Let $a<b$ and let $f\colon…$ be …`)
    let sigAt (j : Nat) : Bool :=
      (s.toks[j]?.map (·.tok == .mopen)).getD false && j > 0 && (s.toks[j - 1]? >>= textWord) == some w!"let" &&
        ((s.toks.drop (j + 1)).takeWhile (·.tok != .mclose)).any fun t => t.tok == .cmd w!"colon" || t.tok == .msym 58
    let j ← (List.range s.toks.length).find? sigAt
    let t1 ← s.toks[j]?
    let body := (s.toks.drop (j + 1)).takeWhile (·.tok != .mclose)
    let k := j + 1 + body.length
    let ci ← body.findIdx? fun t => t.tok == .cmd w!"colon" || t.tok == .msym 58
    let name := body.take ci
    if name.isEmpty then none
    if (s.toks[k + 1]? >>= textWord) != some w!"be" then none
    let rest := s.toks.drop (k + 2)
    let first ← rest.head? >>= textWord
    if [w!"a", w!"an", w!"the"].contains first then none
    if !(rest.any fun t => textWord t == some w!"on" || textWord t == some w!"at") then none
    let pos := t1.pos
    let w (c : Codes) : PTok := ⟨.word c, pos, false⟩
    let p1 := s.toks.take (k + 1) ++ [w w!"be", w w!"a", w w!"function", ⟨.punct 46, pos, false⟩]
    let p2 := [w w!"suppose", w w!"that", t1] ++ name ++ [⟨.mclose, pos, true⟩, w w!"is"] ++ rest
    if parses p1 && parses p2 then some [p1, p2] else
    -- (`… differentiable on $(a,b)$ with $f(a)=f(b)$`: the condition, a hypothesis of its own)
    let wi ← rest.findIdx? fun t => textWord t == some w!"with"
    let p2 := [w w!"suppose", w w!"that", t1] ++ name ++ [⟨.mclose, pos, true⟩, w w!"is"] ++ rest.take wi ++ [⟨.punct 46, pos, false⟩]
    let p3 := [w w!"suppose", w w!"that"] ++ rest.drop (wi + 1)
    if parses p1 && parses p2 && parses p3 then some [p1, p2, p3] else none
  if let some ps := sigOn then return ps.map fun ts => { s with toks := ts }
  -- `Let $f$ be continuous on $[a,b]$ and differentiable on $(a,b)$.` (no signature, no noun): the
  -- object with the first words, then the hypothesis `Suppose that $f$ is differentiable on $(a,b)$.`
  let adjAnd : Option (List (List PTok)) := do
    if (s.toks.head? >>= textWord) != some w!"let" then none
    let t1 ← s.toks[1]?
    if t1.tok != .mopen then none
    -- (the variables, before `be`: formulas, commas and `and`, `$f$ and $g$`)
    let bi ← s.toks.findIdx? fun t => textWord t == some w!"be"
    let subj := (s.toks.take bi).drop 1
    let inMath := subj.foldl (fun (d, ok) t => match t.tok with
      | .mopen => (d + 1, ok) | .mclose => (d - 1, ok)
      | .punct 44 => (d, ok)
      | .word w => (d, ok && (d > 0 || w == w!"and"))
      | _ => (d, ok)) ((0 : Nat), true)
    if !inMath.2 then none
    let several := subj.any fun t => textWord t == some w!"and" || (t.tok == .punct 44)
    let several := several || (subj.filter (·.tok == .mopen)).length > 1 || subj.any (·.tok == .msym 44)
    let rest := s.toks.drop (bi + 1)
    let first ← rest.head? >>= textWord
    if [w!"a", w!"an", w!"the"].contains first then none
    let ai ← rest.findIdx? fun t => textWord t == some w!"and"
    -- (`and` before words, not `and let`, not a formula)
    let next ← rest[ai + 1]? >>= textWord
    if next == w!"let" then none
    let pos := t1.pos
    let w (c : Codes) : PTok := ⟨.word c, pos, false⟩
    let p1 := s.toks.take (bi + 1) ++ rest.take ai ++ [⟨.punct 46, pos, false⟩]
    let p2 := [w w!"suppose", w w!"that"] ++ subj ++ [w (if several then w!"are" else w!"is")] ++ rest.drop (ai + 1)
    if parses p1 && parses p2 then some [p1, p2] else none
  if let some ps := adjAnd then return ps.map fun ts => { s with toks := ts }
  -- `Let $G$ be a finite group whose order is divisible by $p$.`: the binder, then the
  -- hypothesis `Suppose that the order of $G$ is divisible by $p$.`
  let whose : Option (List (List PTok)) := do
    if (s.toks.head? >>= textWord) != some w!"let" then none
    let toks : List PTok := s.toks
    let k : Nat ← (List.range toks.length).find? fun i => (toks[i]? >>= textWord) == some w!"whose"
    let pos : Nat := (toks[k]?.map fun (t : PTok) => t.pos).getD 0
    -- (the variable: the formula before `whose`, or the one after `let`)
    let mathAt (i : Nat) : Option (List PTok) := do
      let t : PTok ← toks[i]?
      if t.tok != Tok.mopen then none
      let body := (toks.drop (i + 1)).takeWhile fun (u : PTok) => u.tok != Tok.mclose
      let close : PTok ← toks[i + 1 + body.length]?
      some ([t] ++ body ++ [close])
    let before : Option (List PTok) := do
      let t : PTok ← toks[k - 1]?
      if t.tok != Tok.mclose || k == 0 then none
      let j ← (List.range (k - 1)).reverse.find? fun i => (toks[i]?.map fun (u : PTok) => u.tok) == some Tok.mopen
      mathAt j
    -- (the variable of the last binder before it: `let $G$ be …`. Not the last one of several, `let $x$ and $y$ be elements of $G$ whose order is $4$`)
    let lastBe : Option (List PTok) := do
      let i ← (List.range k).reverse.find? fun i =>
        match mathAt i with
        | some m => (toks[i + m.length]? >>= textWord) == some w!"be"
        | none => false
      let names := (toks.take i).reverse.takeWhile fun t => textWord t != some w!"let" && textWord t != some w!"be"
      if (toks[i - 1]?).any (fun t => textWord t == some w!"and" || isTextComma t) && !((toks.take i)[i - names.length - 1]? >>= textWord).any (· == w!"be") then none
      mathAt i
    let after : List PTok := toks.drop (k + 1)
    let v ← match before with
      | some m => whoseOwner (toks.take (k - m.length)) m (after.head? >>= textWord) lastBe
      | none => lastBe
    let j : Nat ← after.findIdx? fun t => textWord t == some w!"is" || textWord t == some w!"are"
    if j == 0 then none
    let pre : List PTok := ((toks.take k).reverse.dropWhile isTextComma).reverse
    let p1 : List PTok := pre ++ [⟨.punct 46, pos, false⟩]
    let w (c : Codes) : PTok := ⟨.word c, pos, false⟩
    -- (`Let $H$ be the center of $G$, whose order is $4$.`: a remark about `H`)
    let link : List PTok := if pre.length < k && determinedLast pre then [w w!"hence", ⟨.punct 44, pos, false⟩, w w!"the"] else [w w!"suppose", w w!"that", w w!"the"]
    let p2 : List PTok := link ++ after.take j ++ [⟨.word w!"of", pos, false⟩] ++ v ++ after.drop j
    if !restricts pre (v ++ after) && !aboutRange pre v && parses p1 && parses p2 then some [p1, p2] else none
  if let some ps := whose then return ps.map fun ts => { s with toks := ts }
  -- `Let $G$ be a connected graph in which every vertex has even degree.`: the binder,
  -- then `Suppose that every vertex of $G$ has even degree.`
  let inWhich : Option (List (List PTok)) := do
    if (s.toks.head? >>= textWord) != some w!"let" then none
    let toks : List PTok := s.toks
    let k : Nat ← (List.range toks.length).find? fun i =>
      (toks[i]? >>= textWord) == some w!"in" && (toks[i + 1]? >>= textWord) == some w!"which"
    let pos : Nat := (toks[k]?.map fun (t : PTok) => t.pos).getD 0
    let mathAt (i : Nat) : Option (List PTok) := do
      let t : PTok ← toks[i]?
      if t.tok != Tok.mopen then none
      let body := (toks.drop (i + 1)).takeWhile fun (u : PTok) => u.tok != Tok.mclose
      let close : PTok ← toks[i + 1 + body.length]?
      some ([t] ++ body ++ [close])
    let i ← (List.range k).reverse.find? fun i =>
      match mathAt i with
      | some m => (toks[i + m.length]? >>= textWord) == some w!"be"
      | none => false
    let v ← mathAt i
    let after : List PTok := toks.drop (k + 2)
    -- (`every vertex` is of the object: `every vertex of $G$`)
    let q ← after.head? >>= textWord
    if ![w!"every", w!"each", w!"no", w!"all"].contains q then none
    let nounLen := ((after.drop 1).takeWhile fun (t : PTok) => (textWord t).isSome &&
      ![w!"has", w!"have", w!"is", w!"are", w!"lies", w!"belongs"].contains ((textWord t).getD [])).length
    if nounLen == 0 then none
    -- (`has even degree`: `is of even degree`, as after a formula)
    let tail0 := after.drop (1 + nounLen)
    let tail : List PTok := match tail0 with
      | verb :: nxt :: more =>
        let vw := textWord verb
        let quantity := [w!"even", w!"odd", w!"finite", w!"infinite", w!"prime", w!"positive", w!"degree", w!"order",
          w!"characteristic", w!"dimension", w!"index"]
        if (vw == some w!"has" || vw == some w!"have") && ((textWord nxt).map quantity.contains).getD false then
          [⟨.word (if vw == some w!"has" then w!"is" else w!"are"), verb.pos, false⟩, ⟨.word w!"of", verb.pos, false⟩, nxt] ++ more
        else tail0
      | _ => tail0
    let clause : List PTok := after.take (1 + nounLen) ++ [⟨.word w!"of", pos, false⟩] ++ v ++ tail
    let pre : List PTok := ((toks.take k).reverse.dropWhile isTextComma).reverse
    let p1 : List PTok := pre ++ [⟨.punct 46, pos, false⟩]
    let link : List PTok := if pre.length < k && determinedLast pre then [⟨.word w!"hence", pos, false⟩, ⟨.punct 44, pos, false⟩] else
      [⟨.word w!"suppose", pos, false⟩, ⟨.word w!"that", pos, false⟩]
    let p2 : List PTok := link ++ clause
    if !restricts pre clause && parses p1 && parses p2 then some [p1, p2] else none
  if let some ps := inWhich then return ps.map fun ts => { s with toks := ts }
  -- `Let $G$ and $H$ be groups, with $H$ abelian.`: the binders, then `Suppose that $H$ is
  -- abelian.` (`, with $x$ WORDS [and $y$ WORDS]`, or `, with $φ$`)
  let withAbs : Option (List (List PTok)) := do
    if (s.toks.head? >>= textWord) != some w!"let" then none
    let toks : List PTok := s.toks
    let k ← (List.range toks.length).reverse.find? fun i =>
      (toks[i]?.map isTextComma).getD false && (toks[i + 1]? >>= textWord) == some w!"with" &&
        (toks[i + 2]?.map fun (t : PTok) => t.tok == Tok.mopen).getD false
    let pos : Nat := (toks[k]?.map fun (t : PTok) => t.pos).getD 0
    let w (c : Codes) : PTok := ⟨.word c, pos, false⟩
    -- (the parts `$x$ WORDS`, joined by `and` or `,`)
    let rec parts : Nat → List PTok → List (List PTok) → Option (List (List PTok))
      | 0, _, _ => none
      | f + 1, ts, acc => do
        let t ← ts.head?
        if t.tok != Tok.mopen then none
        let body := (ts.drop 1).takeWhile fun (u : PTok) => u.tok != Tok.mclose
        let cls ← ts[1 + body.length]?
        let rest := ts.drop (2 + body.length)
        let words := rest.takeWhile fun (u : PTok) => !u.math && (match u.tok with
          | .word v => Grammar.lower v != w!"and"
          | .punct 45 => true
          | _ => false)
        let part := [t] ++ body ++ [cls] ++ (if words.isEmpty then [] else [w w!"is"] ++ words)
        let rest := rest.drop words.length
        match rest with
        | [] => some ((part :: acc).reverse)
        | [u] => if !u.math && u.tok == .punct 46 then some ((part :: acc).reverse) else none
        | u :: v :: more =>
          if !u.math && textWord u == some w!"and" then parts f (v :: more) (part :: acc)
          else if isTextComma u then parts f ((if textWord v == some w!"and" then more else v :: more)) (part :: acc)
          else none
    let ps ← parts 6 (toks.drop (k + 2)) []
    -- (a part without words is a condition alone; with several parts, each has its words)
    if ps.length > 1 && ps.any (fun p => !(p.any fun (u : PTok) => textWord u == some w!"is")) then none
    let pre : List PTok := toks.take k
    if restricts pre (toks.drop (k + 2)) || aboutRange pre (toks.drop (k + 2)) then none
    let p1 : List PTok := pre ++ [⟨.punct 46, pos, false⟩]
    let p2 : List PTok := [w w!"suppose", w w!"that"] ++ (ps.intersperse [w w!"and"]).flatten ++ [⟨.punct 46, pos, false⟩]
    let a1 ← accept p1
    let a2 ← accept p2
    some (a1 ++ a2)
  if let some ps := withAbs then return ps.map fun ts => { s with toks := ts }
  -- `Assume that $a>0$ and let $n$ be …`: the hypothesis, then the binder
  let assumeLet : Option (List (List PTok)) := do
    let w0 ← s.toks.head? >>= textWord
    if w0 != w!"assume" && w0 != w!"suppose" then none
    let toks : List PTok := s.toks
    let k ← (List.range toks.length).find? fun i =>
      (toks[i]? >>= textWord) == some w!"and" && (toks[i + 1]? >>= textWord) == some w!"let"
    let pos : Nat := (toks[k]?.map fun (t : PTok) => t.pos).getD 0
    let pre : List PTok := ((toks.take k).reverse.dropWhile isTextComma).reverse
    let p1 : List PTok := pre ++ [⟨.punct 46, pos, false⟩]
    let p2 : List PTok := toks.drop (k + 1)
    let a1 ← accept p1
    let a2 ← accept p2
    some (a1 ++ a2)
  if let some ps := assumeLet then return ps.map fun ts => { s with toks := ts }
  -- `For a group $G$, let $H$ be …`, `Given $x\in A$, let …`: in a result or a proof, the
  -- object (`Let $G$ be a group.`), then the rest. (Not `for some integer $n$, we have …`: this claims that there is one)
  let forLet : Option (List (List PTok)) := do
    if s.ctx.kind == .text then none
    let w0 ← s.toks.head? >>= textWord
    if w0 != w!"for" && w0 != w!"given" then none
    let toks : List PTok := s.toks
    let k ← (List.range toks.length).find? fun i =>
      (toks[i]?.map isTextComma).getD false && ((toks[i + 1]? >>= textWord).map ([w!"let", w!"we"].contains ·)).getD false
    let mid : List PTok := (toks.take k).drop 1
    let pos : Nat := (toks[k]?.map fun (t : PTok) => t.pos).getD 0
    let w (c : Codes) : PTok := ⟨.word c, pos, false⟩
    let first ← mid.head?
    -- (`For $t>0$, let $A_t$ be the set of all real numbers $x$ with $x^2<t$.`: a family, one set for each `t`, and not one set for one number)
    let family : Bool := match chunks (toks.length + 1) toks [] with
      | some (.w _ :: .m r :: .p 44 :: .w l :: .m x :: .w be :: .w art :: _) =>
        l == w!"let" && [w!"be", w!"denote"].contains be && art == w!"the" && (match familyVar x with
          | some (_, n, _) => r.contains (.id n)
          | none => false)
      | _ => false
    if w0 == w!"for" && family then none
    let binder : List PTok ← if first.tok == Tok.mopen then some ([w w!"let"] ++ mid ++ [⟨.punct 46, pos, false⟩]) else do
      let a ← textWord first
      if ![w!"a", w!"an", w!"any"].contains a then none
      -- (the variable: the first formula, a letter)
      let i ← mid.findIdx? fun (t : PTok) => t.tok == Tok.mopen
      let body := (mid.drop (i + 1)).takeWhile fun (u : PTok) => u.tok != Tok.mclose
      let var := (mid.drop i).take (body.length + 2)
      some ([w w!"let"] ++ var ++ [w w!"be", w (if a == w!"an" then w!"an" else w!"a")] ++ (mid.take i).drop 1 ++
        mid.drop (i + body.length + 2) ++ [⟨.punct 46, pos, false⟩])
    let rest : List PTok := toks.drop (k + 1)
    let a1 ← accept binder
    let a2 ← accept rest
    some (a1 ++ a2)
  if let some ps := forLet then return ps.map fun ts => { s with toks := ts }
  -- `Let $Q\in\mathbb{R}^{n\times m}$ have orthonormal columns.`: the binder, then `Suppose
  -- that $Q$ has orthonormal columns.` (`have`, `satisfy`, `contain`, `admit`, `lie`, `belong`)
  let letVerb : Option (List (List PTok)) := do
    let toks : List PTok := s.toks
    let verbs : List (Codes × Codes) := [(w!"have", w!"has"), (w!"satisfy", w!"satisfies"), (w!"contain", w!"contains"),
      (w!"admit", w!"admits"), (w!"lie", w!"lies"), (w!"belong", w!"belongs")]
    let closeAfter (i : Nat) : Nat := i + 2 + ((toks.drop (i + 2)).takeWhile fun (u : PTok) => u.tok != Tok.mclose).length
    let i ← (List.range toks.length).find? fun i =>
      (toks[i]? >>= textWord) == some w!"let" && (toks[i + 1]?.map fun (t : PTok) => t.tok == Tok.mopen).getD false &&
        ((toks[closeAfter i + 1]? >>= textWord).map fun v => (verbs.lookup v).isSome).getD false
    let k := closeAfter i
    let body : List PTok := (toks.drop (i + 2)).take (k - i - 2)
    let v ← toks[k + 1]? >>= textWord
    let third ← verbs.lookup v
    -- (the variable: the letter before `\in`, `\colon`, `:` or `\subseteq`)
    let cut ← body.findIdx? fun (t : PTok) => t.tok == .cmd w!"in" || t.tok == .cmd w!"colon" || t.tok == .msym 58 || t.tok == .cmd w!"subseteq"
    if cut == 0 || (body.take cut).any (fun (t : PTok) => t.tok == .msym 44) then none
    let opn ← toks[i + 1]?
    let pos : Nat := (toks[k + 1]?.map fun (t : PTok) => t.pos).getD 0
    let w (c : Codes) : PTok := ⟨.word c, pos, false⟩
    let p1 : List PTok := toks.take (k + 1) ++ [⟨.punct 46, pos, false⟩]
    let p2 : List PTok := [w w!"suppose", w w!"that", opn] ++ body.take cut ++ [⟨.mclose, pos, true⟩, w third] ++ toks.drop (k + 2)
    let a1 ← accept p1
    let a2 ← accept p2
    some (a1 ++ a2)
  if let some ps := letVerb then return ps.map fun ts => { s with toks := ts }
  -- `CLAIM, where $f$ is a NP.` in a result (not a definition): `Let $f$ be a NP.`, then the
  -- claim (`whereBinder`; a `Let` sentence has its own reading of a where-clause)
  let inResult := match s.ctx.kind with | .result e => e.take 3 != w!"def" | _ => false
  let whereLet : Option (List (List PTok)) := do
    if !inResult || (s.toks.head? >>= textWord) == some w!"let" then none
    let (p1, p2) ← whereBinder s.toks
    match parseSentence { s with toks := p1 } with
    | some (.assume _) | some (.assumeAll _ _) => pure ()
    | _ => none
    let a2 ← accept p2
    some (p1 :: a2)
  if let some ps := whereLet then return ps.map fun ts => { s with toks := ts }
  let (ts, pre) := match whereNotation s.toks with
    | some (rest, nt) => (rest, [nt])
    | none => (s.toks, [])
  let consider := considerAsSet ts
  let ts := consider.getD ts
  let segs := coordSegments ts
  if segs.length < 2 && pre.isEmpty && consider.isNone then none else
  let (binder, main0) := leadingBinder (segs.head?.getD [])
  let verb := leadingVerb main0
  let n := segs.length
  let parts ← (segs.zipIdx.mapM fun (seg, i) => do
    -- (each part but the last ends with a period)
    let seg := if i + 1 < n then
      match seg.getLast? with
      | some t => seg ++ [⟨.punct 46, t.pos, false⟩]
      | none => seg
      else seg
    if i == 0 then (if parses seg then some seg else none) else
    -- (`Let $S$ be the set of all real numbers $x$ with $x>1$ or $x<0$, and $x\ne2$.`: the condition of the description goes on)
    let own := (segs.take i).flatMap describedLetters
    if !own.isEmpty && seg.head?.any opensMath && (seg.takeWhile (·.tok != .mclose)).any fun t => match t.tok with
      | .mvar c => own.contains [c]
      | .cmd c => own.contains (92 :: c)
      | _ => false then none
    if ofDescribed (segs.take i).flatten seg then none else
    let cands : List (List PTok) :=
      if seg.head?.any opensMath then
        (if verb.isEmpty then [] else (if binder.isEmpty then [] else [binder ++ verb ++ seg]) ++ [verb ++ seg])
      else (if binder.isEmpty then [] else [binder ++ seg]) ++ [seg]
    cands.find? parses)
  let all := pre ++ parts
  if all.length < 2 && consider.isNone then none else
  some (all.map fun ts => { s with toks := ts })

/-- The sentences a sentence is made of (see `partsOfAt`): a part may itself be made of
sentences, once. -/
def partsOf (s : Sentence) : Option (List Sentence) := partsOfAt 1 s

end Grammar
end Leanify
