import Leanify.Lex

/-! # Parsing mathematical formulas

A total precedence parser from math-mode tokens to formula trees. It follows TeX
argument conventions (`\frac14`, `c^3`, `D_{1/2}`), standard precedence, and
reads juxtaposition as multiplication or application. Whether `f(x)` is an
application or a product is decided later by types. -/
namespace Leanify

inductive Rel where
  | eq | lt | le | gt | ge | mem | defeq | ne
  /-- `A\subseteq B` and `A\supseteq B`. -/
  | subset | supset
  /-- `A\subsetneq B` and `A\supsetneq B`: inclusion and inequality. -/
  | psubset | psupset
  /-- `x\notin A`. -/
  | nmem
  /-- `a\ll b`: in a binder, `a/b` sufficiently small; in a claim, `|a|\le Cb` for an implied
  constant `C`. `a\gg b`: `b\ll a`. -/
  | ll | gg
  /-- `a\asymp b`: `a\ll b` and `b\ll a`. -/
  | asymp
  /-- `X\sim D`: the random variable `X` has the distribution `D`. -/
  | sim
  /-- `a\mid b`, `a\nmid b`: divisibility of integers. -/
  | dvd | ndvd
  /-- `a\equiv b`: a congruence, read only with its modulus (`\pmod m`). -/
  | equiv
  /-- `X\stackrel{d}{=}Y`: the random variables `X` and `Y` have the same distribution. -/
  | eqd
  /-- `G\cong H`: two types that the article binds are isomorphic. -/
  | cong
  /-- `x\preceq y`: a relation symbol without a meaning of its own (`relSyms`), which is the
  relation that the article binds or defines with it. -/
  | named (sym : Codes)
  deriving DecidableEq, Repr, Lean.ToExpr

inductive MT where
  | id (n : Codes)
  | num (n : Nat)
  | sub (b i : MT)
  | sup (b e : MT)
  | hat (x : MT)
  | app (f : MT) (args : List MT)
  | add (x y : MT) | minus (x y : MT) | mul (x y : MT) | div (x y : MT)
  | neg (x : MT) | abs (x : MT) | frac (x y : MT)
  | minm (args : List MT) | maxm (args : List MT)
  | int (lo hi body : MT) (v : Codes)
  | tuple (xs : List MT)
  | interval (a b : MT)
  /-- An interval with open ends: `(a,b]` is `ival a b true false`. -/
  | ival (a b : MT) (lopen ropen : Bool)
  | setOf (pat dom : MT) (conds : List MT)
  /-- `{pat : conds}`: the variables of `pat` that are not yet bound range over
  the real numbers subject to `conds`. -/
  | setCond (pat : MT) (conds : List MT)
  | image (elem : MT) (v : Codes) (dom : MT)
  | mapsto (pat body : MT)
  | chain (x : MT) (rest : List (Rel × MT))
  | cases (rows : List (MT × MT))
  | sig (name dom cod : MT)
  | conj (xs : List MT)
  /-- `φ, equivalently ψ` in a display: `φ`, and `φ ↔ ψ`. -/
  | equiv (x y : MT)
  /-- `\text{word}` between the formulas of a display (e.g. `where`). -/
  | text (w : Codes)
  /-- `\max\{e : …\}`, `\max_{x\in A} e` (and `\min`): the largest (smallest)
  element of a set of numbers. -/
  | extr (isMax : Bool) (set : MT)
  /-- `\sup S` and `\inf S` (`\sup\{e : …\}`, `\sup_{x\in A} e`): the least upper
  (greatest lower) bound of a set of numbers. -/
  | bound (isSup : Bool) (set : MT)
  /-- `\sum_{v=lo}^{hi} body` and `\prod_{v=lo}^{hi} body`. -/
  | bigop (isSum : Bool) (v : Codes) (lo hi body : MT)
  /-- Connectives between formulas: `\neg`, `\land`, `\lor`, `\Rightarrow`, `\iff`. -/
  | lnot (x : MT) | land (x y : MT) | lor (x y : MT) | limp (x y : MT) | liff (x y : MT)
  /-- `\forall x,y\in A: φ` and `\exists x\in A: φ`. -/
  | quant (isAll : Bool) (vars : List Codes) (dom body : MT)
  /-- A finite set of numbers `\{a,b\}`. -/
  | finset (xs : List MT)
  /-- `\lim_{v\to target} body`. -/
  | limit (v : Codes) (target body : MT)
  deriving Repr, Inhabited, Lean.ToExpr

/-- Math tokens after removing typesetting. -/
inductive MTok where
  | id (n : Codes)
  | digit (d : Nat)
  | sym (c : Nat)
  | cmd (n : Codes)
  | lb | rb
  | setl | setr
  | row
  | diff
  /-- `\text{words}` (letters only). -/
  | text (w : Codes)
  | begin (e : Codes) | finish (e : Codes)
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- A formula `x` as one factor. `x(y+1)` is an application or a product, which the parser does
not know, and the exponent of `x(y+1)^2` is the bracket's where it is a product. In `(x(y+1))^2`
and `\sqrt{x(y+1)}` it is of the whole: the marker `@paren` says so. -/
def Math.asFactor : MT → MT
  -- (`(n(n+1)!)^2`, beside `n(n+1)!^2`)
  | x@(.app (.id [64, 102, 97, 99, 116, 111, 114, 105, 97, 108]) [.app _ [_]]) => .app (.id w!"@paren") [x]
  | x@(.app (.id (64 :: _)) _) => x
  | x@(.app _ [_]) => .app (.id w!"@paren") [x]
  | x => x

namespace MT

/-- Whether a symbol with the subscript `i` is the letter `v`, one with a numeral as subscript (`x_0`). -/
def isWithNumeral (v : Codes) (b i : MT) : Bool :=
  match b, i with
  | .id x, .num n => v == x ++ [95] ++ (Nat.toDigits 10 n).map Char.toNat
  | _, _ => false

/-- Replace the variable `v` by `k` (for the terms of a sum with numeral bounds).
Binders of `v` (an integral or image over `v`, a sum over `v`) are left alone. The exponent of `v^2` and the sign of `v!` are of all of `k`. -/
def substId (v : Codes) (k : MT) : Nat → MT → MT
  | 0, m => m
  | f + 1, m =>
    let go := substId v k f
    let whole (x : MT) : MT := match x with
      | .id n => if n == v then Math.asFactor k else x
      | .sub b i => if isWithNumeral v b i then Math.asFactor k else go x
      | _ => go x
    match m with
    | .id n => if n == v then k else .id n
    | .num n => .num n
    | .sub b i => if isWithNumeral v b i then k else .sub (go b) (go i)
    | .sup b e => .sup (whole b) (go e)
    | .hat x => .hat (go x)
    | .app (.id [64, 102, 97, 99, 116, 111, 114, 105, 97, 108]) [x] => .app (.id w!"@factorial") [whole x]
    | .app g args => .app (go g) (args.map go)
    | .add x y => .add (go x) (go y)
    | .minus x y => .minus (go x) (go y)
    | .mul x y => .mul (go x) (go y)
    | .div x y => .div (go x) (go y)
    | .neg x => .neg (go x)
    | .abs x => .abs (go x)
    | .frac x y => .frac (go x) (go y)
    | .minm xs => .minm (xs.map go)
    | .maxm xs => .maxm (xs.map go)
    | .int lo hi body w => .int (go lo) (go hi) (if w == v then body else go body) w
    | .tuple xs => .tuple (xs.map go)
    | .interval a b => .interval (go a) (go b)
    | .ival a b l r => .ival (go a) (go b) l r
    | .setOf pat dom conds => .setOf pat (go dom) conds
    | .setCond pat conds => .setCond pat conds
    | .image e w dom => .image (if w == v then e else go e) w (go dom)
    | .mapsto pat body => .mapsto pat body
    | .chain x rest => .chain (go x) (rest.map fun (r, y) => (r, go y))
    | .cases rows => .cases (rows.map fun (a, b) => (go a, go b))
    | .sig n d c => .sig n d c
    | .conj xs => .conj (xs.map go)
    | .equiv x y => .equiv (go x) (go y)
    | .text w => .text w
    | .extr b st => .extr b (go st)
    | .bound b st => .bound b (go st)
    | .bigop b w lo hi body => .bigop b w (go lo) (go hi) (if w == v then body else go body)
    | .lnot x => .lnot (go x)
    | .land x y => .land (go x) (go y)
    | .lor x y => .lor (go x) (go y)
    | .limp x y => .limp (go x) (go y)
    | .liff x y => .liff (go x) (go y)
    | .quant b vs dom body => .quant b vs (go dom) (if vs.contains v then body else go body)
    | .finset xs => .finset (xs.map go)
    | .limit w t body => .limit w (go t) (if w == v then body else go body)

/-- The subformulas of a formula. -/
def children : MT → List MT
  | .sub b i | .sup b i => [b, i]
  | .hat x | .neg x | .abs x | .lnot x => [x]
  | .app f as => f :: as
  | .add x y | .minus x y | .mul x y | .div x y | .frac x y | .equiv x y
  | .land x y | .lor x y | .limp x y | .liff x y => [x, y]
  | .minm xs | .maxm xs | .tuple xs | .conj xs | .finset xs => xs
  | .int lo hi b _ => [lo, hi, b]
  | .interval a b | .ival a b _ _ => [a, b]
  | .setOf p d cs => p :: d :: cs
  | .setCond p cs => p :: cs
  | .image e _ d => [e, d]
  | .mapsto p b => [p, b]
  | .chain x rs => x :: rs.map (·.2)
  | .cases rows => rows.flatMap fun (a, b) => [a, b]
  | .sig n d c => [n, d, c]
  | .extr _ s | .bound _ s => [s]
  | .bigop _ _ lo hi b => [lo, hi, b]
  | .quant _ _ d b => [d, b]
  | .limit _ t b => [t, b]
  | _ => []

/-- The names in a formula. -/
def names : Nat → MT → List Codes
  | 0, _ => []
  | f + 1, m => match m with | .id w => [w] | _ => (children m).flatMap (names f)

/-- Whether the letter `v` occurs in a formula. -/
def mentions (v : Codes) : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m => (match m with | .id w => w == v | .sub b i => isWithNumeral v b i | _ => false) || (children m).any (mentions v f)

/-- A formula in which the letters `vs` that have a numeral as subscript (`x_0`) are names, as the letters without one. -/
def withNames (vs : List Codes) (m : MT) : MT := vs.foldl (fun m v => if v.contains 95 then substId v (.id v) 64 m else m) m

/-- A term `t` that a sum, an integral, a limit or a set around it gives a letter of its own, one of `ws`, or (`quant`) a quantifier. -/
def besideOne (quant : Bool) (ws : List Codes) (t : MT) : MT :=
  match t with
  | .app (.id s) _ => if s != w!"@with" && ws.any (fun w => mentions w 32 t) then .app (.id w!"@with") [t, .tuple (ws.map .id), .num (if quant then 1 else 0)] else t
  | _ => if ws.any (fun w => mentions w 32 t) then .app (.id w!"@with") [t, .tuple (ws.map .id), .num (if quant then 1 else 0)] else t

/-- The term of `besideOne`, the letters, and whether a quantifier binds them. -/
def besideParts (m : MT) : MT × List Codes × Bool :=
  match m with
  | .app (.id s) [t, .tuple ws, .num q] =>
    if s == w!"@with" then (t, ws.filterMap (fun w => match w with | .id x => some x | _ => none), q == 1) else (m, [], false)
  | _ => (m, [], false)

/-- `valueTerms` of a formula in which the letter `v` is a name. -/
def valueTermsOf (v : Codes) : Nat → MT → List MT
  | 0, _ => []
  | f + 1, m =>
    let go (xs : List MT) : List MT := xs.flatMap (valueTermsOf v f)
    match m with
    | .sub b i => (if mentions v 32 i then [m] else []) ++ go [b, i]
    | .app g args =>
      let named : Bool := match g with
        | .id n => n.head? != some 64
        | .sup (.id _) (.id p) => p.all (· == 39)
        | .sub (.id _) _ => true
        | _ => false
      (if named && args.any (mentions v 32) then [m] else []) ++ go (g :: args)
    | .bigop _ w lo hi b => go [lo, hi] ++ (if w == v then [] else (go [b]).map (besideOne false [w]))
    | .int lo hi b w => go [lo, hi] ++ (if w == v then [] else (go [b]).map (besideOne false [w]))
    | .image e w d => go [d] ++ (if w == v then [] else (go [e]).map (besideOne false [w]))
    | .limit w t b => go [t] ++ (if w == v then [] else (go [b]).map (besideOne false [w]))
    | .quant _ vs d b => if vs.contains v then [] else go [d] ++ (go [b]).map (besideOne true vs)
    | .setOf p d cs => go [d] ++ (if mentions v 32 p then [] else (go (p :: cs)).map (besideOne false (names 16 p)))
    | .setCond p cs => if mentions v 32 p then [] else (go (p :: cs)).map (besideOne false (names 16 p))
    | .mapsto p b => if mentions v 32 p then [] else (go [b]).map (besideOne false (names 16 p))
    | _ => go (children m)

/-- The terms with the letter `v` in their subscript or among their arguments (`x_v`, `x_{v+1}`, `f(v)`, `f'(v-1)`), where no sum,
integral, limit, map or quantifier of the formula binds `v`. A term that also has a letter which one of these binds is marked
(`besideOne`). In the terms, a letter `x_0` is a name (`withNames`). -/
def valueTerms (v : Codes) (f : Nat) (m : MT) : List MT := valueTermsOf v f (withNames [v] m)

/-- The sums, integrals, limits, maps and sets in a formula: the letters that one binds, what says their range, what it binds them in, and
whether it is an integral between two bounds. -/
def boundParts : Nat → MT → List (List Codes × List MT × List MT × Bool)
  | 0, _ => []
  | f + 1, m =>
    (match m with
    | .bigop _ w lo hi b => [([w], [lo, hi], [b], false)]
    | .int lo hi b w => [([w], [lo, hi], [b], true)]
    | .image e w d => [([w], [d], [e], false)]
    | .limit w t b => [([w], [t], [b], false)]
    | .quant _ vs d b => [(vs, [d], [b], false)]
    | .setOf p d cs => [(names 16 p, d :: cs, p :: cs, false)]
    | .setCond p cs => [(names 16 p, cs, p :: cs, false)]
    | .mapsto p b => [(names 16 p, [], [b], false)]
    | .app _ args => args.filterMap fun a => match a with
      | .mapsto p b => some (names 16 p, args.filter (fun a => match a with | .mapsto _ _ => false | _ => true), [b], false)
      | _ => none
    | _ => []) ++ (children m).flatMap (boundParts f)

end MT

namespace Math

/-- The named functions of one argument: LaTeX's operator names (`\sin`, `\cosh`,
`\arctan`, `\deg`, `\det`, `\ker`; `\ln` is `\log`) and `\Re`, `\Im`. Such a name applies to what follows it,
with or without parentheses (`\cosh x`, `\sin^2 x`). This is syntax: what a name means is
said by the core (`\exp`, `\log`, `\sin`, `\cos`, `\tan`) or by a field of the
vocabulary (`\cosh` in `hyperbolic`), and a name without a meaning is reported. -/
def wFunctions : List Codes := [w!"exp", w!"log", w!"ln", w!"sin", w!"cos", w!"tan", w!"Re", w!"Im",
  w!"sinh", w!"cosh", w!"tanh", w!"coth", w!"cot", w!"sec", w!"csc",
  w!"arcsin", w!"arccos", w!"arctan", w!"deg", w!"det", w!"ker", w!"dim",
  -- (no command of an article: the reading of `$G/N$` writes it, `Doc.Notation.quotients`)
  w!"@quot"]

/-- Those whose argument is an object and no number: `\deg p/2` is half the degree. -/
def measures : List Codes := [w!"deg", w!"det", w!"ker", w!"dim", w!"Re", w!"Im", w!"@quot"]

def isReals : MT → Bool
  | .id n => n == w!"\\mathbb{R}"
  | _ => false

def isNats : MT → Bool
  | .id n => n == w!"\\mathbb{N}"
  | _ => false

/-- `\mathbb{N}_0`: the natural numbers with `0`. -/
def natsSub : List MTok → Option (Codes × List MTok)
  | .digit 0 :: rest => some (w!"\\mathbb{N}_0", rest)
  | .lb :: .digit 0 :: .rb :: rest => some (w!"\\mathbb{N}_0", rest)
  | _ => none

/-- The subscript of a ray of real numbers: `\mathbb{R}_+` (also `_{+}`), `_{>0}`, `_{\ge0}`. The first and the last one are two names, for an article can say
what `\mathbb{R}_+` is; without that they are one set (`Elab.builtinConst`). -/
def realsSub : List MTok → Option (Codes × List MTok)
  | .sym 43 :: rest | .lb :: .sym 43 :: .rb :: rest => some (w!"\\mathbb{R}_+", rest)
  | .lb :: .sym 62 :: .digit 0 :: .rb :: rest => some (w!"\\mathbb{R}_{>0}", rest)
  | .lb :: .cmd c :: .digit 0 :: .rb :: rest =>
    if c == w!"ge" || c == w!"geq" then some (w!"\\mathbb{R}_{\\ge0}", rest) else none
  | _ => none

/-- A set of numbers with a sign as superscript, `\mathbb{R}^+`, `\mathbb{R}^*`, `\mathbb{Z}^\times`: a name that the article has to define, for the text does
not say whether `0` belongs to it, and no power. What is wrong with it where nothing defines it. -/
def markedSet : MT → Option Codes
  | .sup (.id r) (.id d) =>
    let marks : List Codes := [[43], [45], [42], w!"\\ast", w!"\\star", w!"\\times"]
    if !(w!"\\mathbb{").isPrefixOf r || !marks.contains d then none else
    let name := r ++ w!"^" ++ d
    let ray : Bool := r == w!"\\mathbb{R}"
    let set : Codes :=
      if ray && d == [43] then w!"(0,\\infty)" else if ray && d == [45] then w!"(-\\infty,0)"
      else if (w!"\\mathbb{R}_").isPrefixOf r then w!"(0,\\infty)"
      else if d == [43] then w!"\\{x\\in" ++ r ++ w!":x>0\\}" else if d == [45] then w!"\\{x\\in" ++ r ++ w!":x<0\\}"
      else r ++ w!"\\setminus\\{0\\}"
    some (w!"nothing says what $" ++ name ++ w!"$ is: write the set ($" ++ set ++ w!"$), or say it first (We write $" ++ name ++ w!"$ for $" ++ set ++ w!"$.)")
  | _ => none

/-- Connectives between formulas, from the loosest. -/
def wIff : List Codes := [w!"iff", w!"Leftrightarrow", w!"Longleftrightarrow"]
def wImp : List Codes := [w!"Rightarrow", w!"implies", w!"Longrightarrow"]
/-- The relation symbols without a meaning of their own: each is the relation that the
article binds (`Let $\preceq$ be a relation on $X$.`) or defines with it. Each with the number of its character, by which a quotient is named. -/
def relSymTable : List (Codes × Nat) :=
  [(w!"preceq", 8828), (w!"succeq", 8829), (w!"prec", 8826), (w!"succ", 8827), (w!"simeq", 8771),
   (w!"sqsubseteq", 8849), (w!"sqsupseteq", 8850), (w!"sqsubset", 8847), (w!"sqsupset", 8848),
   (w!"lesssim", 8818), (w!"gtrsim", 8819), (w!"trianglelefteq", 8884), (w!"trianglerighteq", 8885),
   (w!"vartriangleleft", 8882), (w!"vartriangleright", 8883), (w!"rightsquigarrow", 8669),
   (w!"smile", 8995), (w!"frown", 8994), (w!"bowtie", 8904), (w!"curlyeqprec", 8926), (w!"curlyeqsucc", 8927)]

/-- Their commands. -/
def relSyms : List Codes := relSymTable.map (·.1)

/-- The infix operation symbols without a meaning of their own: each is the operation that
the article binds (`Let $\star$ be a binary operation on $X$.`) or defines with it. -/
def opSyms : List Codes :=
  [w!"star", w!"bullet", w!"diamond", w!"odot", w!"boxplus", w!"boxtimes", w!"boxdot", w!"circledast",
   w!"circledcirc", w!"ominus", w!"oslash", w!"triangleright", w!"triangleleft", w!"bigtriangleup",
   w!"bigtriangledown", w!"uplus", w!"amalg", w!"wr", w!"ltimes", w!"rtimes", w!"curlywedge", w!"curlyvee",
   w!"barwedge", w!"veebar", w!"dotplus", w!"divideontimes", w!"lozenge", w!"heartsuit", w!"clubsuit", w!"spadesuit"]

/-- The symbols that are names where they stand alone (`$\sim$`, `${\star}$`): of a relation
or an operation of the article. -/
def nameSyms : List Codes := [w!"sim"] ++ relSyms ++ opSyms

def wOr : List Codes := [w!"lor", w!"vee"]
def wAnd : List Codes := [w!"land", w!"wedge"]
def wConnectives : List Codes := wIff ++ wImp ++ wOr ++ wAnd ++ [w!"neg", w!"lnot", w!"forall", w!"exists"]

/-- The fonts in which a letter is a name of its own: `\mathbf{x}`, `\mathcal{F}`. In the other ones a word is a name (`\mathrm{Var}`), and a letter names
a set, a measure or an operator (`\mathbb{R}`). -/
def letterFonts : List Codes := [w!"mathcal", w!"mathbf", w!"mathit", w!"mathsf", w!"mathfrak", w!"mathscr", w!"mathtt", w!"boldsymbol", w!"bm"]

/-- The commands for fonts. -/
def wFonts : List Codes := letterFonts ++ [w!"mathbb", w!"mathrm", w!"operatorname"]

/-- The commands for dots; the lexer writes the others as one of them (`\dotsc`, `Lex.mathAlias`). -/
def wDots : List Codes := [w!"dots", w!"ldots", w!"cdots"]

/-- Accents that make a new symbol (`\overline{\rho}` is not `\rho`). -/
def decorations : List Codes := [w!"overline", w!"bar", w!"tilde", w!"underline", w!"check",
  w!"widetilde", w!"dot", w!"ddot", w!"breve", w!"acute", w!"grave", w!"vec", w!"mathring",
  w!"widecheck", w!"overrightarrow"]

/-- Commands that name a variable: the Greek letters and `\ell`. -/
def greekNames : List Codes :=
  [w!"alpha", w!"beta", w!"gamma", w!"delta", w!"epsilon", w!"varepsilon", w!"zeta", w!"eta",
   w!"theta", w!"vartheta", w!"iota", w!"kappa", w!"lambda", w!"mu", w!"nu", w!"xi", w!"pi",
   w!"varpi", w!"rho", w!"varrho", w!"sigma", w!"varsigma", w!"tau", w!"upsilon", w!"phi",
   w!"varphi", w!"chi", w!"psi", w!"omega", w!"Gamma", w!"Delta", w!"Theta", w!"Lambda", w!"Xi",
   w!"Pi", w!"Sigma", w!"Upsilon", w!"Phi", w!"Psi", w!"Omega", w!"ell"]

/-- Whether a name has a mark that the reading joins with its letter (`Leanify/Marks.lean`): primes (`x'`), a star, a sign or a
number above (`x^*`, `T^-`, `x^{(1)}`), a sign below (`a_+`), a hat (`hat{x}`). No command of LaTeX is such a name. -/
def isMarked (n : Codes) : Bool :=
  n.head? != some 64 && (n.getLast? == some 39 || n.contains 94 || n.take 4 == w!"hat{" ||
    ((n.getLast? == some 43 || n.getLast? == some 45) && n.contains 95))

/-- Such a name without its mark (a hat stays: `\hat{x}` is no letter with something after it). -/
def markBase (n : Codes) : Codes := n.takeWhile fun c => c != 39 && c != 94 && c != 95

/-- Whether a token stands for a name with an index or an accent that the article has given a meaning (`Marks.ownNames`): `@:x_0` for the symbol
`x_0`, `@:\bar{x}` for `\bar x`, and `@;\gamma` for the letter of a family in front of its index, `\gamma_T`. -/
def isOwnName (n : Codes) : Bool := n.take 2 == [64, 58] || n.take 2 == [64, 59]

/-- Whether a token stands for a letter in a font, `mathbf{x}` for `\mathbf{x}` (`keyTok` of such a name). -/
def isFontName (n : Codes) : Bool := match n.reverse with
  | 125 :: _ :: 123 :: font => letterFonts.contains font.reverse
  | _ => false

/-- The name that a token stands for which the reading makes and no command of LaTeX is: a letter with a
mark that the text introduces as a name (`x'`, `\lambda^*`, `Leanify/Marks.lean`), a name of the article with an index or an accent
(`isOwnName`), a letter in a font (`isFontName`), and the words of a value (`@the length of $`, `Natural.valueInWords`). -/
def fusedName (n : Codes) : Option Codes :=
  if isMarked n then some (if (markBase n).length == 1 then n else 92 :: n)
  else if n.take 5 == w!"@the " then some n
  else if isOwnName n then some (n.drop 2)
  else if isFontName n then some (92 :: n) else none

/-- The letter in a font at the head of the tokens, with braces or without (`\mathbf{x}`, `\bm x`): its name, and what follows it. -/
def fontLetter : List PTok → Option (Codes × List PTok)
  | ⟨.cmd n, _, _⟩ :: ⟨.lbrace, _, _⟩ :: ⟨.mvar c, _, _⟩ :: ⟨.rbrace, _, _⟩ :: r =>
    if letterFonts.contains n then some (92 :: n ++ [123, c, 125], r) else none
  | ⟨.cmd n, _, _⟩ :: ⟨.mvar c, _, _⟩ :: r => if letterFonts.contains n then some (92 :: n ++ [123, c, 125], r) else none
  | _ => none

/-- The formula of such a name: `x_0` is the letter `x` with the index `0`. -/
def ownTerm (n : Codes) : MT :=
  if n.take 2 == [64, 59] then .id (n.drop 2) else
  let b := n.takeWhile (· != 95)
  let i := n.drop (b.length + 1)
  if b.isEmpty || i.isEmpty || n.head? == some 64 then .id n
  else if i.all fun c => 48 ≤ c && c ≤ 57 then .sub (.id b) (.num (i.foldl (fun k c => 10 * k + (c - 48)) 0))
  else if (if i.head? == some 92 then i.drop 1 else i.drop 1 ++ i.take 1).all (fun c => 97 ≤ c && c ≤ 122 || 65 ≤ c && c ≤ 90) && (i.length == 1 || i.head? == some 92) then
    .sub (.id b) (.id i)
  else .id n

/-- Whether a command names a variable: a Greek letter, or a name with a mark. -/
def isNameCmd (n : Codes) : Bool := greekNames.contains n || isMarked n

/-- The name of a variable by its command: `\lambda`, `x'`. -/
def cmdKey (n : Codes) : Codes := (fusedName n).getD (92 :: n)

/-- The token of a name: `x`, `\lambda`, `x'`. -/
def keyTok (v : Codes) : Option Tok := match v with
  | [c] => some (.mvar c)
  | 92 :: n => some (.cmd n)
  | n => if isMarked n then some (.cmd n) else none

/-- The ordinary operator that is kept beside a notation of the article with the same sign (`Notation.usual`):
`@!setminus` is `\setminus`, `@!/` the sign `/`. -/
def usualSign : Codes → Option MTok
  | [64, 33, c] => some (.sym c)
  | 64 :: 33 :: n => some (.cmd n)
  | _ => none

/-- Join font commands with their letters; `\mathrm{d}` is a differential. -/
def simplify : Nat → List PTok → Option (List MTok)
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, t :: ts =>
    match t.tok with
    | .mvar c => (MTok.id [c] :: ·) <$> simplify f ts
    | .mnum d => (MTok.digit d :: ·) <$> simplify f ts
    | .msym c =>
      -- (`x^{\star}`, `x_{\star}`: a mark of the name, not the symbol as a name)
      (match ts with
      | ⟨.lbrace, _, _⟩ :: ⟨.cmd n, _, _⟩ :: ⟨.rbrace, _, _⟩ :: rest =>
        if (c == 94 || c == 95) && nameSyms.contains n then
          ([MTok.sym c, MTok.lb, MTok.cmd n, MTok.rb] ++ ·) <$> simplify f rest
        else (MTok.sym c :: ·) <$> simplify f ts
      | _ => (MTok.sym c :: ·) <$> simplify f ts)
    | .lbrace =>
      -- `{\sim}`: the symbol as a name (a relation that the article binds, `$X/{\sim}$`)
      (match ts with
      | ⟨.cmd n, _, _⟩ :: ⟨.rbrace, _, _⟩ :: rest =>
        if nameSyms.contains n then (MTok.id ([92] ++ n) :: ·) <$> simplify f rest else (MTok.lb :: ·) <$> simplify f ts
      | _ => (MTok.lb :: ·) <$> simplify f ts)
    | .rbrace => (MTok.rb :: ·) <$> simplify f ts
    | .csym 123 => (MTok.setl :: ·) <$> simplify f ts
    | .csym 125 => (MTok.setr :: ·) <$> simplify f ts
    | .csym 124 => (MTok.cmd w!"Vert" :: ·) <$> simplify f ts
    | .csym 92 => (MTok.row :: ·) <$> simplify f ts
    | .csym 35 => (MTok.cmd [35] :: ·) <$> simplify f ts
    | .begin e => (MTok.begin e :: ·) <$> simplify f ts
    | .finish e => (MTok.finish e :: ·) <$> simplify f ts
    | .ref _ _ => simplify f ts
    | .cmd n =>
      if let some s := usualSign n then (s :: ·) <$> simplify f ts
      else if n.take 2 == [64, 59] then (MTok.id n :: ·) <$> simplify f ts
      else if (fusedName n).isSome then (MTok.id (cmdKey n) :: ·) <$> simplify f ts
      else if n == w!"longmapsto" then (MTok.cmd w!"mapsto" :: ·) <$> simplify f ts
      else if n == w!"text" then
        match ts with
        | ⟨.lbrace, _, _⟩ :: rest =>
          let inner := rest.takeWhile (fun p => p.tok != .rbrace)
          let word := inner.filterMap (fun p => match p.tok with | .mvar c => some c | _ => none)
          -- (`\text{for every integer }`: its words, one by one)
          let words := inner.filterMap (fun p => match p.tok with | .word w => some w | _ => none)
          if !words.isEmpty && inner.all (fun p => match p.tok with | .word _ | .punct _ => true | _ => false) then
            -- (`\text{otherwise.}`: the punctuation that ends the display)
            let last : List MTok := match inner.reverse with
              | p :: _ => (match p.tok with
                | .punct 46 => [.sym 46]
                | .punct 44 => [.sym 44]
                | _ => [])
              | [] => []
            ((words.map MTok.text ++ last) ++ ·) <$> simplify f (rest.drop (inner.length + 1))
          else if word.length != inner.length then none
          else (MTok.text word :: ·) <$> simplify f (rest.drop (inner.length + 1))
        | _ => none
      else if wFonts.contains n then
        match ts with
        -- `\mathbf 1`, `\mathbb{1}`: the indicator (of the condition or the set after it)
        | ⟨.mnum 1, _, _⟩ :: rest =>
          if n == w!"mathbf" || n == w!"mathbb" then (MTok.cmd w!"@ind" :: ·) <$> simplify f rest else none
        | ⟨.lbrace, _, _⟩ :: ⟨.mnum 1, _, _⟩ :: ⟨.rbrace, _, _⟩ :: rest =>
          if n == w!"mathbf" || n == w!"mathbb" then (MTok.cmd w!"@ind" :: ·) <$> simplify f rest else none
        | ⟨.lbrace, _, _⟩ :: rest =>
          let letters := rest.takeWhile (fun p => match p.tok with | .mvar _ => true | _ => false)
          let word := letters.filterMap (fun p => match p.tok with | .mvar c => some c | _ => none)
          match rest.drop letters.length with
          | ⟨.rbrace, _, _⟩ :: rest' =>
            if n == w!"mathrm" && word == w!"d" then (MTok.diff :: ·) <$> simplify f rest'
            -- `\mathrm{i}`: the imaginary unit
            else if n == w!"mathrm" && word == w!"i" then (MTok.id w!"\\mathrm{i}" :: ·) <$> simplify f rest'
            else if n == w!"mathrm" || n == w!"operatorname" then (MTok.id word :: ·) <$> simplify f rest'
            else (MTok.id ([92] ++ n ++ [123] ++ word ++ [125]) :: ·) <$> simplify f rest'
          | _ => none
        -- `\mathbb R`: a single letter without braces
        | ⟨.mvar c, _, _⟩ :: rest =>
          if n == w!"mathrm" && c == 105 then (MTok.id w!"\\mathrm{i}" :: ·) <$> simplify f rest
          else if n == w!"mathrm" || n == w!"operatorname" then (MTok.id [c] :: ·) <$> simplify f rest
          else (MTok.id ([92] ++ n ++ [123, c, 125]) :: ·) <$> simplify f rest
        | _ => none
      else if n == w!"tfrac" || n == w!"dfrac" then (MTok.cmd w!"frac" :: ·) <$> simplify f ts
      -- a decorated symbol `\overline{\rho}` is a name of its own
      else if decorations.contains n then
        match ts with
        | ⟨.lbrace, _, _⟩ :: ⟨inner, _, _⟩ :: ⟨.rbrace, _, _⟩ :: rest =>
          let name : Option Codes := match inner with
            | .mvar c => some [c]
            | .cmd m => some ([92] ++ m)
            | _ => none
          match name with
          | some nm => (MTok.id ([92] ++ n ++ [123] ++ nm ++ [125]) :: ·) <$> simplify f rest
          | none => (MTok.cmd n :: ·) <$> simplify f ts
        -- `\bar x`: a single letter without braces
        | ⟨.mvar c, _, _⟩ :: rest => (MTok.id ([92] ++ n ++ [123, c, 125]) :: ·) <$> simplify f rest
        -- `\bar{\mathbf{x}}`: a letter in a font, also without the outer braces (`Notation.unbraceFont`)
        | ⟨.lbrace, _, _⟩ :: r => (match fontLetter r with
          | some (k, ⟨.rbrace, _, _⟩ :: rest) => (MTok.id ([92] ++ n ++ [123] ++ k ++ [125]) :: ·) <$> simplify f rest
          | _ => (MTok.cmd n :: ·) <$> simplify f ts)
        | _ => (match fontLetter ts with
          | some (k, rest) => (MTok.id ([92] ++ n ++ [123] ++ k ++ [125]) :: ·) <$> simplify f rest
          | none => (MTok.cmd n :: ·) <$> simplify f ts)
      else (MTok.cmd n :: ·) <$> simplify f ts
    | _ => none

def isDigitTok : MTok → Bool | .digit _ => true | _ => false

def relOf : MTok → Option Rel
  | .sym 61 => some .eq
  | .sym 60 => some .lt
  | .sym 62 => some .gt
  | .cmd n =>
    if n == w!"le" || n == w!"leq" then some .le
    else if n == w!"ge" || n == w!"geq" then some .ge
    else if n == w!"in" then some .mem
    else if n == w!"coloneqq" then some .defeq
    else if n == w!"neq" || n == w!"ne" then some .ne
    else if n == w!"notin" then some .nmem
    else if n == w!"subseteq" || n == w!"subseteqq" then some .subset
    else if n == w!"supseteq" || n == w!"supseteqq" then some .supset
    else if n == w!"subsetneq" || n == w!"subsetneqq" || n == w!"varsubsetneq" || n == w!"varsubsetneqq" then some .psubset
    else if n == w!"supsetneq" || n == w!"supsetneqq" || n == w!"varsupsetneq" || n == w!"varsupsetneqq" then some .psupset
    else if n == w!"ll" then some .ll
    else if n == w!"gg" then some .gg
    else if n == w!"asymp" then some .asymp
    else if n == w!"sim" then some .sim
    else if n == w!"mid" || n == w!"divides" then some .dvd
    else if n == w!"nmid" then some .ndvd
    else if n == w!"equiv" then some .equiv
    else if n == w!"leanifyeqd" then some .eqd
    else if n == w!"cong" then some .cong
    else if relSyms.contains n then some (.named ([92] ++ n))
    else none
  | _ => none

/-- A relation symbol with a stroke through it (`\nsim`, `\nleq`, `\npreceq`): the symbol
that it negates, as `\not` before the symbol does. -/
def negRel (n : Codes) : Option MTok :=
  if n == w!"nsim" then some (.cmd w!"sim")
  else if n == w!"nleq" then some (.cmd w!"le")
  else if n == w!"ngeq" then some (.cmd w!"ge")
  else if n == w!"nless" then some (.sym 60)
  else if n == w!"ngtr" then some (.sym 62)
  else if n == w!"nprec" then some (.cmd w!"prec")
  else if n == w!"nsucc" then some (.cmd w!"succ")
  else if n == w!"npreceq" then some (.cmd w!"preceq")
  else if n == w!"nsucceq" then some (.cmd w!"succeq")
  else if n == w!"nsubseteq" then some (.cmd w!"subseteq")
  else if n == w!"nsupseteq" then some (.cmd w!"supseteq")
  else if n == w!"ncong" then some (.cmd w!"cong")
  else none

/-- The tokens up to the next `\|` (`\Vert`) outside brackets, and the rest after it. -/
def untilVert : Nat → Int → List MTok → List MTok → Option (List MTok × List MTok)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | f + 1, d, acc, t :: ts =>
    if d == 0 && t == .cmd w!"Vert" then some (acc.reverse, ts) else
    match t with
    | .lb | .setl | .sym 40 | .sym 91 | .begin _ => untilVert f (d + 1) (t :: acc) ts
    | .rb | .setr | .sym 41 | .sym 93 | .finish _ => untilVert f (d - 1) (t :: acc) ts
    | _ => untilVert f d (t :: acc) ts

/-- The tokens up to the command `\c` outside brackets (`\rVert`, `\rangle`), and the rest after
it. -/
def untilCmd : Nat → Codes → Int → List MTok → List MTok → Option (List MTok × List MTok)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, _, [] => none
  | f + 1, c, d, acc, t :: ts =>
    if d == 0 && t == .cmd c then some (acc.reverse, ts) else
    match t with
    | .lb | .setl | .sym 40 | .sym 91 | .begin _ => untilCmd f c (d + 1) (t :: acc) ts
    | .rb | .setr | .sym 41 | .sym 93 | .finish _ => untilCmd f c (d - 1) (t :: acc) ts
    | _ => untilCmd f c d (t :: acc) ts

/-- The position of a bar `|_` outside brackets (`T|_{A}`, a restriction), if there is one. -/
def restrictBar (ts : List MTok) : Option Nat :=
  let rec go : Nat → Int → List MTok → Option Nat
    | _, _, [] => none
    | k, d, t :: rest =>
      match t, rest with
      | .sym 124, .sym 95 :: _ => if d == 0 then some k else go (k + 1) d rest
      | .lb, _ | .setl, _ | .sym 40, _ | .sym 91, _ => go (k + 1) (d + 1) rest
      | .rb, _ | .setr, _ | .sym 41, _ | .sym 93, _ => go (k + 1) (d - 1) rest
      | _, _ => go (k + 1) d rest
  go 0 0 ts

/-- The tokens up to the `}` that closes a group whose `{` was read, and the tokens after it. -/
def untilClose : Nat → Nat → List MTok → List MTok → Option (List MTok × List MTok)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | f + 1, d, acc, t :: ts =>
    match t with
    | .rb => if d == 0 then some (acc.reverse, ts) else untilClose f (d - 1) (t :: acc) ts
    | .lb => untilClose f (d + 1) (t :: acc) ts
    | _ => untilClose f d (t :: acc) ts

/-- `ts` split at `sep` outside brackets. -/
def splitOuter (sep : MTok) : Nat → Int → List MTok → List MTok → List (List MTok) → List (List MTok)
  | 0, _, cur, _, acc => (cur.reverse :: acc).reverse
  | _ + 1, _, cur, [], acc => (cur.reverse :: acc).reverse
  | f + 1, d, cur, t :: ts, acc =>
    if d == 0 && t == sep then splitOuter sep f d [] ts (cur.reverse :: acc) else
    let d' := match t with
      | .lb | .setl | .sym 40 | .sym 91 | .begin _ => d + 1
      | .rb | .setr | .sym 41 | .sym 93 | .finish _ => d - 1
      | _ => d
    splitOuter sep f d' (t :: cur) ts acc

/-- The conditions in the subscript of `\max_{…}`, `\sup_{…}` (the tokens after `_`): one
formula, formulas separated by commas, or the rows of a `\substack`; and the tokens after
the subscript. -/
def subParts (ts : List MTok) : Option (List (List MTok) × List MTok) :=
  match ts with
  | .lb :: rest => do
    let (inner, after) ← untilClose (rest.length + 1) 0 [] rest
    let parts := match inner with
      | .cmd s :: .lb :: body =>
        if s == w!"substack" then
          match body.reverse with
          | .rb :: b => splitOuter .row (b.length + 1) 0 [] b.reverse []
          | _ => [inner]
        else splitOuter (.sym 44) (inner.length + 1) 0 [] inner []
      | _ => splitOuter (.sym 44) (inner.length + 1) 0 [] inner []
    let parts := parts.filter (!·.isEmpty)
    if parts.isEmpty then none else some (parts, after)
  | t :: after => some ([[t]], after)
  | [] => none

/-- Names of indices: an extremum over an index bounded by inequalities ranges over the
integers, a limit of a sequence (`n\to\infty`) over the natural numbers. -/
def indexNames : List Codes := [w!"n", w!"m", w!"k", w!"j", w!"i", w!"N", w!"M", w!"K"]

/-- The letters that name an integer where the text introduces them by a bound alone (`Let
$n\ge2$.`, `there is $1\le k<n$ such that …`): the indices without `M` and `K`, which name
constants there (`there is $K>0$ such that …`). -/
def indexLetters : List Codes := [w!"n", w!"m", w!"k", w!"j", w!"i", w!"N"]

/-- Such a letter, also with a subscript or primes (`n_0`, `k_j`, `n'`). -/
def isIndexLetter (v : Codes) : Bool := indexLetters.contains (markBase v)

/-- One of the `indexNames`, also with primes (`n'`). -/
def isIndexName (v : Codes) : Bool := indexNames.contains (if isMarked v then markBase v else v)

/-- The domain of a binder that is a bound alone (`Let $n\ge2$.`, `for every $a<x\le b$`): the
text says the bound and not what the letter is, which its name then says (`isIndexLetter`: an
integer, otherwise a real number). `$x\in[2,\infty)$` says it, and has no mark. -/
def alone (d : MT) : MT := .app (.id w!"@bound") [d]

/-- A domain without the mark of `alone`, and whether it had one. -/
def aloneOf (d : MT) : MT × Bool :=
  match d with
  | .app (.id s) [x] => if s == w!"@bound" then (x, true) else (d, false)
  | _ => (d, false)

/-- The range of `x` in `for all $x\ne0$` and `for all $x\ne0,1$`: every value but `bs`. -/
def otherThan (bs : List MT) : MT :=
  .setOf (.id w!"x@") (.id w!"\\mathbb{R}") (bs.map fun b => .chain (.id w!"x@") [(.ne, b)])

/-- The values that such a range leaves out. -/
def otherThanOf (d : MT) : Option (List MT) :=
  match d with
  | .setOf (.id x) _ cs => if x != w!"x@" then none else cs.mapM fun c => match c with
    | .chain _ [(.ne, b)] => some b
    | _ => none
  | _ => none

/-- The domain, below the mark of `alone`, of `x` in `for all $x$ and $y\in A$`: the words do not say whether `x` lies in the set of
`y` too. -/
def shared (y : Codes) : MT := .app (.id w!"@shared") [.id y]

/-- The letter `y` of such a domain. -/
def sharedWith (d : MT) : Option Codes :=
  match d with
  | .app (.id s) [.id y] => if s == w!"@shared" then some y else none
  | _ => none

/-- Whether the domain is a bound alone (`$x>0$`), not a letter without any domain (`for all $x$`). -/
def boundAlone (d : MT) : Bool :=
  let isInf (m : MT) : Bool := match m with | .id c | .neg (.id c) => c == w!"\\infty" | _ => false
  match aloneOf d with
  | (.id _, _) => false
  | (.ival lo hi _ _, b) => b && !(isInf lo && isInf hi)
  | (x, b) => b && (sharedWith x).isNone

/-- The value of a numeral or a quotient of numerals: numerator and denominator. -/
def numeralOf (m : MT) : Option (Int × Nat) :=
  let pos (m : MT) : Option (Int × Nat) := match m with
    | .num n => some (n, 1)
    | .frac (.num a) (.num b) | .div (.num a) (.num b) => if b == 0 then none else some (a, b)
    | _ => none
  match m with
  | .neg x => (pos x).map fun (a, b) => (-a, b)
  | x => pos x

/-- Why a bound alone does not say what its letters `vs` are, with the words to write; `none`:
it does. An index letter is an integer, but not

* in one list with a letter that is none (`$n,a>0$`);
* `$k>0$` and `$m>0$`, which are written for real constants as well;
* where a numeral of the bound is no integer (`$k\ge\frac12$`), or no integer is within it
  (`$0<k<1$`), or none but the end of a half-open one (`$0\le k<1$`, a constant);
* without any bound (`for every $n$`).

And `for all $x$ and $y\in A$` does not say what `x` is (`shared`). -/
def aloneIssue (vs : List Codes) (d : MT) : Option Codes :=
  if let (some y, x :: _) := (sharedWith d, vs) then
    some (w!"the words do not say whether $" ++ x ++ w!"$ lies in the set of $" ++ y ++ w!"$ too: write for all $" ++ x ++ w!"," ++ y ++
      w!"\\in A$, or say what $" ++ x ++ w!"$ is (for every real number $" ++ x ++ w!"$ and every $" ++ y ++ w!"\\in A$)")
  else
  match vs.find? isIndexLetter with
  | none => none
  | some v =>
    let name := w!"$" ++ v ++ w!"$"
    match vs.find? (!isIndexLetter ·) with
    | some r => some (name ++ w!" names an integer and $" ++ r ++ w!"$ a real number, and one bound introduces both: give each its own (Let " ++
        name ++ w!" be an integer and let $" ++ r ++ w!"$ be a real number …)")
    | none =>
      -- (`$n\ne0$`: an integer, as `$n\ge1$`)
      if (otherThanOf d).isSome then
        if v.head? == some 107 || v.head? == some 109 then
          some (name ++ w!" with $\\ne$ alone is written for an integer and for a real constant: say what it is (an integer " ++ name ++
            w!", a real number " ++ name ++ w!")")
        else none
      else
      let inf : MT := .id w!"\\infty"
      let (lo, hi, lopen, hopen) : MT × MT × Bool × Bool := match d with
        | .interval a b => (a, b, false, false)
        | .ival a b l h => (a, b, l, h)
        | _ => (.neg inf, inf, true, true)
      let say (why : Codes) : Option Codes := some (why ++ w!": say what it is (an integer " ++ name ++ w!", a real number " ++ name ++ w!")")
      let isInf (m : MT) : Bool := match m with | .id c | .neg (.id c) => c == w!"\\infty" | _ => false
      if isInf lo && isInf hi then some (w!"nothing says what " ++ name ++ w!" is: write an integer " ++ name ++
        w!", or give its bound ($" ++ v ++ w!"\\ge1$)") else
      let constant := match lo with
        | .num 0 => lopen && isInf hi && (v.head? == some 107 || v.head? == some 109)
        | _ => false
      if constant then
        some (w!"$" ++ v ++ w!">0$ alone is written for an integer and for a real constant: write $" ++ v ++
          w!"\\ge1$ for an integer, or say a real number " ++ name) else
      let l := numeralOf lo
      let h := numeralOf hi
      let whole (x : Option (Int × Nat)) : Bool := match x with
        | some (a, b) => a % (b : Int) == 0
        | none => true
      if !whole l || !whole h then say (w!"the bound on " ++ name ++ w!" is no integer") else
      match l, h with
      | some (a, b), some (a', b') =>
        let least := a / (b : Int) + (if lopen then 1 else 0)
        let greatest := a' / (b' : Int) - (if hopen then 1 else 0)
        if greatest < least then say (w!"no integer is within the bound on " ++ name)
        else if greatest == least && lopen != hopen then say (w!"the only integer within the bound on " ++ name ++ w!" is an end of it") else none
      | _, _ => none

/-- Whether a range between two numerals has no integer, or none but the end of a half-open one (`$0<k<1$`, `$0\le k<1$`): what `aloneIssue` says of a bound
alone, for the bounds of a hypothesis. -/
def fewIntegers (d : MT) : Bool := match d with
  | .ival lo hi lopen hopen => match numeralOf lo, numeralOf hi with
    | some (a, b), some (a', b') =>
      let least := a / (b : Int) + (if lopen || a % (b : Int) != 0 then 1 else 0)
      let greatest := a' / (b' : Int) - (if hopen && a' % (b' : Int) == 0 then 1 else 0)
      greatest < least || (greatest == least && lopen != hopen)
    | _, _ => false
  | _ => false

/-- The real numbers, as the domain of a set `\{1\le t\le N : φ\}` whose variable has no
stated domain and is not an index: written `(-\infty,\infty)`, so that the reading of
such a set knows that the text did not say `t\in\mathbb{R}` (its number of elements is
not read, since an article that counts such `t` means integers). -/
def unstatedReals : MT := .ival (.neg (.id w!"\\infty")) (.id w!"\\infty") true true

/-- The domain of the letters `vs` that the text gives without one (`$x_i\ge0$ for all $i$`, `$f(x)\ge0$ for all $x$`): the terms
of the formula `m` that have a letter in a subscript or as an argument say what it ranges over
(`Elab.valueDomain`), and where they do not, `dflt`. -/
def valueDom (dflt : MT) (vs : List Codes) (m : MT) : MT :=
  if vs.all fun v => (MT.valueTerms v 64 m).isEmpty then dflt else .app (.id w!"@values") [dflt]

/-- Such a domain with the terms of the formulas `fs` that say it, for a binder that is read apart from them, and the letters
`later` that the same words bind after it. A letter without a domain has the mark of `alone`. -/
def withUses (vs : List Codes) (fs : List MT) (d : MT) (later : List Codes := []) : MT :=
  let dflt : Option MT := match d with
    | .app (.id s) (x :: _) => if s == w!"@values" then some x else if s == w!"@bound" && !boundAlone d then some d else none
    | _ => none
  match dflt with
  | some x =>
    let uses := fs.flatMap fun m => vs.flatMap fun v => MT.valueTerms v 64 m
    if uses.isEmpty then x else .app (.id w!"@values") (x :: .tuple (later.map .id) :: uses)
  | none => d

/-- The default and the terms of such a domain, and the letters after it. -/
def valueUses (d : MT) : Option (MT × List MT × List Codes) :=
  match d with
  | .app (.id s) (dflt :: .tuple ls :: uses) => if s == w!"@values" then some (dflt, uses, ls.flatMap (MT.names 4)) else none
  | .app (.id s) (dflt :: uses) => if s == w!"@values" then some (dflt, uses, []) else none
  | _ => none

/-- The variable of the sets of values that such a domain is read as. -/
def valueVar : Codes := (("\\@v").toList).map Char.toNat

/-- Whether two formulas are the same (`n`, `2m+1`, `n_0`, `(0,\infty)`), or two relations of formulas (`n\ge1`). -/
def sameTerm : Nat → MT → MT → Bool
  | 0, _, _ => false
  | f + 1, x, y =>
    let same (xs ys : List MT) : Bool := xs.length == ys.length && (xs.zip ys).all fun (a, b) => sameTerm f a b
    match x, y with
    | .num a, .num b => a == b
    | .id a, .id b => a == b
    | .tuple a, .tuple b | .finset a, .finset b | .conj a, .conj b | .minm a, .minm b | .maxm a, .maxm b => same a b
    | .app g a, .app h b => sameTerm f g h && same a b
    | .hat a, .hat b | .abs a, .abs b => sameTerm f a b
    | .setOf p d cs, .setOf p' d' cs' => sameTerm f p p' && sameTerm f d d' && same cs cs'
    | .setCond p cs, .setCond p' cs' => sameTerm f p p' && same cs cs'
    | .image a v d, .image b w d' => v == w && sameTerm f a b && sameTerm f d d'
    | .add a b, .add c d | .minus a b, .minus c d | .mul a b, .mul c d | .div a b, .div c d | .frac a b, .frac c d
    | .sub a b, .sub c d | .sup a b, .sup c d => sameTerm f a c && sameTerm f b d
    | .neg a, .neg b => sameTerm f a b
    | .chain a rs, .chain b ss => sameTerm f a b && rs.length == ss.length &&
        (rs.zip ss).all fun ((r, c), (s, d)) => r == s && sameTerm f c d
    | .interval a b, .interval c d => sameTerm f a c && sameTerm f b d
    | .ival a b l r, .ival c d l' r' => l == l' && r == r' && sameTerm f a c && sameTerm f b d
    | _, _ => false

def isUnstatedReals : MT → Bool
  | .ival (.neg (.id a)) (.id b) true true => a == w!"\\infty" && b == w!"\\infty"
  | _ => false

/-- A bound on one letter (`$j<5$`, `$1\le j<5$`): the letter, and the bound as the domain of a binder. -/
def boundOf (φ : MT) : Option (Codes × MT) :=
  let inf : MT := .id w!"\\infty"
  match φ with
  | .chain (.id v) [(.ge, a)] => some (v, .ival a inf false true)
  | .chain (.id v) [(.gt, a)] => some (v, .ival a inf true true)
  | .chain (.id v) [(.le, b)] => some (v, .ival (.neg inf) b true false)
  | .chain (.id v) [(.lt, b)] => some (v, .ival (.neg inf) b true true)
  | .chain a [(r, .id v), (s, b)] =>
    if (r == .lt || r == .le) && (s == .lt || s == .le) then some (v, .ival a b (r == .lt) (s == .lt)) else none
  | _ => none

/-- Whether a domain, below the mark of `alone`, is the one of a letter that the words bind without a domain and without a bound
(`Grammar.bareDomain`). -/
def isBareDomain (d : MT) : Bool :=
  isUnstatedReals d || (match d with | .id n => n == w!"\\mathbb{R}" | _ => false)

/-- The two variables of `\max_{(u,v)\in A^2} e` and `\sup_{u,v\in A} e`, each with its
set: the extremum is over the values of `e` at all pairs. -/
def extrRange2 (conds : List MT) : Option ((Codes × MT) × (Codes × MT)) :=
  match conds with
  | [.chain (.tuple [.id u, .id v]) [(.mem, .sup d (.num 2))]] => if u == v then none else some ((u, d), (v, d))
  | [.id u, .chain (.id v) [(.mem, d)]] => if u == v then none else some ((u, d), (v, d))
  | [.chain (.id u) [(.mem, d1)], .chain (.id v) [(.mem, d2)]] => if u == v then none else some ((u, d1), (v, d2))
  | _ => none

/-- Whether a name can be a variable by its look alone: a letter, with or without a mark (`i'`), and not one of the constants `\pi` and `e`. -/
def isPlainLetter (v : Codes) : Bool :=
  let b := if isMarked v then markBase v else v
  (match b with
    | [c] => c != 101 && ((65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122))
    | 92 :: n => n != w!"pi" && greekNames.contains n
    | _ => false)

/-- The letters between the two bounds of `1\le i<j\le n` and `a<x<y<b` under an operator, at least two of them, each with the relation on its left: all of them are
variables of the operator. With the lower bound, the relation before the upper one, and the upper bound. `n\ge j>i\ge1` is read from its right end. -/
def orderedLetters (conds : List MT) : Option (MT × List (Rel × Codes) × Rel × MT) := do
  let [.chain x rs] := conds | none
  let down : Bool := rs.all fun (r, _) => r == .ge || r == .gt
  let up : Bool := rs.all fun (r, _) => r == .le || r == .lt
  if !down && !up then none
  let terms := x :: rs.map (·.2)
  let rels := rs.map fun (r, _) => if r == .lt || r == .gt then Rel.lt else Rel.le
  let (terms, rels) := if down then (terms.reverse, rels.reverse) else (terms, rels)
  let lo :: above := terms | none
  let (r, hi) :: between := (rels.zip above).reverse | none
  let vs ← between.reverse.mapM fun (r, v) => match v with
    | .id v => if isPlainLetter v then some (r, v) else none
    | _ => none
  if vs.length < 2 || (vs.map (·.2)).eraseDups.length != vs.length then none
  some (lo, vs, r, hi)

/-- The sum (the product) `op` of `body` over such letters, one inside the other. Every letter but the last goes up to the upper bound: where it leaves no room for the
next one, the sum inside is empty. A letter that a sum bounds is an integer. -/
def orderedTerms (op : Codes) (r : Rel) (hi body : MT) : MT → List (Rel × Codes) → MT
  | _, [] => body
  | lo, [(r1, v)] => .app (.id op) [.setOf (.id v) (.id w!"\\mathbb{Z}") [.chain lo [(r1, .id v), (r, hi)]], .mapsto (.id v) body]
  | lo, (r1, v) :: vs => .app (.id op) [.setOf (.id v) (.id w!"\\mathbb{Z}") [.chain lo [(r1, .id v), (.le, hi)]],
      .mapsto (.id v) (orderedTerms op r hi body (.id v) vs)]

/-- `\sum_{1\le i<j\le n} e`: these sums, marked with the number of the letters, none of which may have a meaning already (`Elab.notAgain`). -/
def orderedSum (op : Codes) (lo : MT) (vs : List (Rel × Codes)) (r : Rel) (hi body : MT) : MT :=
  match orderedTerms op r hi body lo vs with
  | .app o xs => .app o (xs ++ [.num vs.length])
  | m => m

/-- The set of the values of `body` at such letters, as one below a maximum or a supremum (`extrImage`). An index is an integer, any other letter a real number, as
in `extrRange`. -/
def orderedValues (r : Rel) (hi body : MT) : MT → List (Rel × Codes) → MT
  | _, [] => body
  | lo, [(r1, v)] => .image body v (if isIndexName v then .setOf (.id v) (.id w!"\\mathbb{Z}") [.chain lo [(r1, .id v), (r, hi)]]
      else .ival lo hi (r1 == .lt) (r == .lt))
  | lo, (r1, v) :: vs => .image (orderedValues r hi body (.id v) vs) v (if isIndexName v then .setOf (.id v) (.id w!"\\mathbb{Z}") [.chain lo [(r1, .id v)]]
      else .ival lo (.id w!"\\infty") (r1 == .lt) true)

/-- `body` at the values of the variables that `conds` names, where they are several: `\max_{(u,v)\in A^2} e`, `\sup_{u,v\in A} e`, `\max_{1\le i<j\le n} e`. -/
def extrImage (conds : List MT) (body : MT) : Option MT :=
  match extrRange2 conds with
  | some ((u, d1), (v, d2)) => some (.image (.image body v d2) u d1)
  | none => (orderedLetters conds).map fun (lo, vs, r, hi) => orderedValues r hi body lo vs

/-- The variable of an extremum and the set it ranges over, from the conditions of its
subscript: `x\in A` (and conditions), bounds (`0\le t<1`, `t\ge0`), or conditions the
first of which bounds the variable (`n\ge1,\ \omega(n)\le k`). A variable bounded by
inequalities alone ranges over the real numbers (`\mathbb{R}`), an index over the
integers. -/
def extrRange (conds : List MT) : Option (Codes × MT) :=
  let ival (lo : MT) (r1 : Rel) (hi : MT) (r2 : Rel) : Option MT :=
    if (r1 == .lt || r1 == .le) && (r2 == .lt || r2 == .le) then some (.ival lo hi (r1 == .lt) (r2 == .lt))
    else none
  let inf := MT.id w!"\\infty"
  let bounds : Option (Codes × MT) := match conds with
    | [.chain lo [(r1, .id v), (r2, hi)]] => (ival lo r1 hi r2).map (v, ·)
    | [.chain (.id v) [(.ge, lo)]] => some (v, .ival lo inf false true)
    | [.chain (.id v) [(.gt, lo)]] => some (v, .ival lo inf true true)
    | [.chain (.id v) [(.le, hi)]] => some (v, .ival (.neg inf) hi true false)
    | [.chain (.id v) [(.lt, hi)]] => some (v, .ival (.neg inf) hi true true)
    | _ => none
  match conds, bounds with
  | [.chain (.id v) [(.mem, dom)]], _ => some (v, dom)
  | .chain (.id v) [(.mem, dom)] :: rest, _ => some (v, .setOf (.id v) dom rest)
  | _, some (v, d) => if isIndexName v then some (v, .setOf (.id v) (.id w!"\\mathbb{Z}") conds) else some (v, d)
  | c :: _, none =>
    let v? := match c with
      | .chain (.id v) _ => some v
      | .chain _ ((_, .id v) :: _ :: _) => some v
      | _ => none
    v?.map fun v => (v, .setOf (.id v) (.id (if isIndexName v then w!"\\mathbb{Z}" else w!"\\mathbb{R}")) conds)
  | [], _ => none

/-- A term `x\star y` of an operation symbol of the article (`opSyms`). -/
def opApp (m : MT) : Bool := match m with
  | .app (.id s) [_, _] => s.head? == some 92 && opSyms.contains (s.drop 1)
  | _ => false

/-- Whether the tokens are one group in parentheses, `(…)`. -/
def parenClosed (ts : List MTok) : Bool :=
  let rec go : List MTok → Nat → Bool
    | [], _ => false
    | t :: rest, d =>
      let d' := if t == .sym 40 then d + 1 else if t == .sym 41 then d - 1 else d
      if d' == 0 then rest.isEmpty else go rest d'
  ts.head? == some (.sym 40) && go ts 0

/-- The meet `a\sqcap b` of two elements of a lattice. -/
def meetApp (m : MT) : Bool := match m with
  | .app (.id s) [_, _] => s == w!"\\sqcap"
  | _ => false

/-- A term `x\star y` that was read from tokens without parentheses around it, where it is
an operand of a sum or of another operation symbol: marked (`@opchain`), and not read, since
the printed text does not say which is applied first. `sum`: beside `+` or `-`, where this holds
of a meet `x\sqcap y` too. -/
def markOp (m : MT) (consumed : List MTok) (sum : Bool := false) : MT :=
  if (opApp m || (sum && meetApp m)) && !parenClosed consumed then .app (.id w!"@opchain") [m] else m

/-- The term `m` before the tokens `ts`, marked as in `markOp` if one of the signs `signs` is next. -/
def markBefore (signs : List MTok) (ts : List MTok) (m : MT) : MT :=
  if ts.head?.any signs.contains then .app (.id w!"@opchain") [m] else m

/-- Tokens that may begin an implicit product factor. -/
def startsFactor : MTok → Bool
  | .id _ | .digit _ | .lb | .setl => true
  | .sym 40 => true
  | .cmd n => n == w!"frac" || n == w!"int" || n == w!"min" || n == w!"max" || n == w!"sup" ||
      n == w!"limsup" || n == w!"liminf" || n == w!"lVert" ||
      n == w!"inf" || n == w!"sum" || n == w!"prod" || n == w!"lim" || n == w!"binom" ||
      n == w!"bigcap" || n == w!"bigcup" || n == w!"bigsqcup" ||
      n == w!"tbinom" || n == w!"dbinom" || n == w!"widehat"
      || n == w!"hat" || (!(relOf (.cmd n)).isSome && n != w!"not" && (negRel n).isNone && n != w!"mapsto" && n != w!"to" &&
        n != w!"cdot" && n != w!"qquad" && n != w!"quad" && n != w!"times" && n != w!"top" && n != w!"perp" &&
        !opSyms.contains n && n != w!"cup" && n != w!"oplus" && n != w!"cap" && n != w!"sqcup" && n != w!"sqcap" && n != w!"circ" && n != w!"setminus" && !wConnectives.contains n && n != w!"rfloor" && n != w!"rceil" &&
        n != w!"approx" && n != w!"ldots" && n != w!"rVert" && n != w!"rangle" && n != w!"pmod" && n != w!"cdots" &&
        n != w!"dots")
  | _ => false

/-- Does an implicit factor that begins with `ts` belong, by every convention, to the product
and not to what stands before it? A big operator (`1/n\sum_i x_i`), a named function
(`\sin x\cos y`) and a differential with a plain `d` (`\sin x\,dx`) do. -/
def ownFactor : List MTok → Bool
  | .cmd n :: _ => n == w!"sum" || n == w!"prod" || n == w!"int" || wFunctions.contains n
  | .id [100] :: .id _ :: _ => true
  | _ => false

/-- An argument of a named function without parentheses that a further factor may continue: a
letter or a number, with subscripts and exponents (`x` of `\log xy`, `2` of `\sin 2x`). A
fraction, a root or an absolute value shows where it ends. -/
def openArg : MT → Bool
  -- (not a name of several letters: `\operatorname{im}` of `\dim\operatorname{im}T` takes the `T`)
  | .id n => n.length ≤ 1 || n.head? == some 92
  | .num _ => true
  | .sub b _ | .sup b _ => openArg b
  | _ => false

/-- Whether a quotient `x/…` has the letter of the argument `x`, a power of it or its root as its denominator, and no factor behind it: `x/x`, `n/n^2`, `n/\sqrt n`. Nobody
writes such a quotient as an argument: `\sin x/x` is `\frac{\sin x}x`. Not `x/(x+1)`, not `n/n!`. -/
def namesArgument (x : MT) (d : List MTok) : Bool :=
  let v : Codes := match x with
    | .id v | .sup (.id v) _ => v
    | _ => []
  let is (t : MTok) : Bool := !v.isEmpty && (t == .id v || match t with | .cmd n => v == 92 :: n | _ => false)
  -- (behind the letter, with its exponent)
  let power (r : List MTok) : Option (List MTok) := match r with
    | .sym 94 :: .lb :: r => let g := r.takeWhile (· != .rb); if g.contains .lb then none else some (r.drop (g.length + 1))
    | .sym 94 :: _ :: r => some r
    | r => some r
  let rest : Option (List MTok) := match d with
    | .cmd n :: .lb :: t :: .rb :: r => if n == w!"sqrt" && is t then some r else none
    | .cmd n :: t :: r => if n == w!"sqrt" then (if is t then some r else none) else if is (.cmd n) then power (t :: r) else none
    | t :: r => if is t then power r else none
    | [] => none
  rest.any fun r => !(r.head?.any fun t => startsFactor t || t == .sym 33 || t == .sym 95 || t == .sym 39) || ownFactor r

/-- The letters of the subscripts of a formula (`a_n`, `b_{n+1}`: `n`), the index of a
sequence's terms. -/
def subLetters : Nat → MT → List Codes
  | 0, _ => []
  | f + 1, m => match m with
    | .sub b i => subLetters f b ++ idsOf f i
    | .add x y | .minus x y | .mul x y | .div x y | .frac x y | .sup x y => subLetters f x ++ subLetters f y
    | .neg x | .abs x | .hat x => subLetters f x
    | .app g xs => subLetters f g ++ xs.flatMap (subLetters f)
    | _ => []
where
  idsOf : Nat → MT → List Codes
    | 0, _ => []
    | f + 1, m => match m with
      | .id v => if v.length == 1 then [v] else []
      | .add x y | .minus x y | .mul x y => idsOf f x ++ idsOf f y
      | _ => []

/-- Heads that may be applied to a parenthesized argument list. -/
def appHead : MT → Bool
  -- `n!` and `\binom{n}{k}` are values, not functions (`k!\,(n-k)!` is a product)
  | .app (.id (64 :: _)) _ => false
  | .id _ | .sub _ _ | .hat _ | .app _ _ => true
  -- `f'(x)`, `R_b^-(z)`
  -- (the inverse of a function with a subscript in its name, `\Phi_{\mathrm N}^{-1}(u)`)
  | .sup (.sub (.id _) (.id _)) (.neg (.num 1)) => true
  -- (and a starred name, `\tau^*(C)`)
  | .sup _ (.id n) => n == w!"\\top" || n == w!"\\perp" || n == [39] || n == [45] || n == [43] || n == [42]
  -- the inverse function `f^{-1}`
  | .sup (.id _) (.neg (.num 1)) => true
  | _ => false

/-- A sum, a product or a quotient: before a factor it stands in parentheses, or it is the product of the factors so far. -/
def compound : MT → Bool
  | .add _ _ | .minus _ _ | .neg _ | .mul _ _ | .div _ _ | .frac _ _ => true
  | _ => false

/-- A letter, a letter with a subscript, or a number, with or without a minus sign. -/
def bareAtom : MT → Bool
  | .neg x => match x with | .id _ | .num _ | .sub (.id _) _ => true | _ => false
  | .id _ | .num _ | .sub (.id _) _ => true
  | _ => false

/-- The tokens of a letter or a number up to the closing parenthesis, and the rest. -/
def bareArg (ts : List MTok) : Option (List MTok × List MTok) :=
  let inner := ts.takeWhile (· != .sym 41)
  let plain (t : MTok) : Bool := match t with
    | .id _ | .digit _ | .lb | .rb | .sym 95 | .sym 45 => true
    | .cmd c => greekNames.contains c
    | _ => false
  if inner.isEmpty || inner.length > 12 || !inner.all plain then none else
  match ts.drop inner.length with
  | _ :: rest => match rest with
    | .sym 95 :: _ | .sym 39 :: _ | .sym 33 :: _ => none
    | _ => some (inner, rest)
  | [] => none

/-- The integrand and the variable of `e\,dx` written with a plain `d`. In
`\int\int e\,dx\,dy` the inner integral has read all of `e\,dx\,dy` and taken the last
variable: that variable is the outer integral's, and the inner one takes the one before. -/
def plainDiff : Nat → MT → Option (MT × Codes)
  | 0, _ => none
  | _ + 1, .mul (.mul b (.id [100])) (.id v) => some (b, v)
  | _ + 1, .mul (.id [100]) (.id v) => some (.num 1, v)
  | g + 1, .int lo hi b v => do
    let (b', v') ← plainDiff g b
    some (.int lo hi b' v', v)
  | _, _ => none

inductive Mode where
  | top              -- relations, chains, mapsto
  | additive (bar : Bool)
  | product (bar : Bool)
  | factor (bar : Bool)
  | postfix (bar : Bool) (x : MT)
  | atom (bar : Bool)
  | number (acc : Nat)
  | args (acc : List MT)
  | group              -- a braced group or single token (TeX argument)
  | casesRows (acc : List (MT × MT))
  | list (sep : Nat) (acc : List MT)   -- comma separated items until a closer
  deriving Inhabited

abbrev R := Option (MT × List MTok)

def expect (t : MTok) : List MTok → Option (List MTok)
  | u :: us => if u == t then some us else none
  | [] => none

/-- A chain of relations. `X\stackrel{d}{=}Y` alone is the collective condition that `X`
and `Y` are identically distributed (field `randomvariables`). -/
def chainOf (x : MT) (rels : List (Rel × MT)) : MT :=
  match rels with
  | [] => x
  | [(.eqd, y)] => .app (.id (("@identdist".toList).map Char.toNat)) [x, y]
  | _ => .chain x rels

/-- The tokens of a set in braces up to its closing brace, and the rest after it. -/
def untilSetr : Nat → Int → List MTok → List MTok → Option (List MTok × List MTok)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | f + 1, d, acc, t :: ts =>
    if d == 0 && t == .setr then some (acc.reverse, ts) else
    match t with
    | .lb | .setl | .sym 40 | .sym 91 | .begin _ => untilSetr f (d + 1) (t :: acc) ts
    | .rb | .setr | .sym 41 | .sym 93 | .finish _ => untilSetr f (d - 1) (t :: acc) ts
    | _ => untilSetr f d (t :: acc) ts

/-- The parts of a list of tokens between its commas outside brackets. -/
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

/-- The name of the integer that an interval of integers `\{1,\dots,n\}` is the set of: a
name that no article writes (a command of LaTeX has no `@`). -/
def intervalVar : Codes := (("\\@i").toList).map Char.toNat

/-- A formula `x` in parentheses or braces before the tokens `rest`: one factor (`asFactor`) for
an exponent or a factorial that follows. -/
def bracketed (x : MT) (rest : List MTok) : MT :=
  match rest with
  | .sym 94 :: _ | .sym 33 :: _ => asFactor x
  | _ => x

/-- Whether one pair of parentheses holds all of these tokens: `(x(y+1))`. -/
def inOnePair (ts : List MTok) : Bool :=
  let rec go : Nat → List MTok → Bool
    | _, [] => false
    | d, t :: rest =>
      match t with
      | .lb | .setl | .sym 40 | .sym 91 | .begin _ => go (d + 1) rest
      | .rb | .setr | .sym 41 | .sym 93 | .finish _ => if d ≤ 1 then rest.isEmpty else go (d - 1) rest
      | _ => go d rest
  ts.head? == some (.sym 40) && go 0 ts

/-! ### Terms with an ellipsis

`x_1+\cdots+x_n` is about the terms `x_i`, for the integers `i` from `1` to `n`. The dots leave out what the
terms beside them show: the terms are instances of one general term, the last one written before the dots and
the first one after them (`x_1` and `x_n`, `\frac1{n_1}` and `\frac1{n_k}`), or the last term is the general
one (`n^2` in `1+4+9+\cdots+n^2`). The terms before the dots must be the values of the general term one after
the other: `x_1+x_3+\dots+x_{2n-1}` is not the sum of the `x_i` from `x_3` on. This is checked with numbers
(`Sample`), and what fails the check is not read. -/

/-! The value of a formula where each letter is a fixed large number and each sequence or function a fixed
polynomial, modulo a prime. Equal terms have equal values; two terms that differ have different values but
for a coincidence, and a term is read by its general term, not by its value. -/

namespace Sample

def P : Nat := 2305843009213693951

/-- `acc * b ^ e` modulo `P`. -/
def pow : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, b, e, acc => if e == 0 then acc else pow f (b * b % P) (e / 2) (if e % 2 == 1 then acc * b % P else acc)

def inv (x : Nat) : Nat := pow 64 x (P - 2) 1

/-- A value modulo `P`, and the integer that it is, for an exponent. -/
structure Val where
  v : Nat
  z : Option Int

def val (v : Nat) (z : Option Int) : Val := ⟨v % P, z.filter fun z => z.natAbs < 2 ^ 200⟩

def code (c : Codes) : Nat := c.foldl (fun h x => (h * 8191 + x + 1) % P) 17

/-- The value of a function without a meaning here. -/
def mix (h : Nat) (xs : List Nat) : Val :=
  ⟨xs.foldl (fun h x => (h * h + 1000003 * x + 97 * (x * x % P) + 12345) % P) (h % P), none⟩

def eval : Nat → MT → Option Val
  | 0, _ => none
  | f + 1, m =>
    let two (x y : MT) (g : Val → Val → Option Val) : Option Val := do g (← eval f x) (← eval f y)
    let quot (x y : MT) : Option Val := two x y fun a b => if b.v == 0 then none else some ⟨a.v * inv b.v % P, none⟩
    let prod (a b : Val) : Val := val (a.v * b.v) (do some ((← a.z) * (← b.z)))
    match m with
    | .num n => some (val n (some n))
    | .id c => let k := 1000 + code c % 100003; some ⟨k, some k⟩
    | .sub b i => two b i fun x y => some (mix 1 [x.v, y.v])
    | .sup b e => two b e fun x y => match y.z with
      | some z =>
        let p := pow 200 x.v z.natAbs 1
        if z ≥ 0 then some (val p (if z.natAbs ≤ 64 then x.z.map (· ^ z.natAbs) else none))
        else if p == 0 then none else some ⟨inv p, none⟩
      | none => some (mix 2 [x.v, y.v])
    | .hat x => do some (mix 3 [(← eval f x).v])
    | .abs x => do
      let a ← eval f x
      match a.z with | some z => some (val z.natAbs (some z.natAbs)) | none => some (mix 4 [a.v])
    | .add x y => two x y fun a b => some (val (a.v + b.v) (do some ((← a.z) + (← b.z))))
    | .minus x y => two x y fun a b => some (val (a.v + (P - b.v)) (do some ((← a.z) - (← b.z))))
    | .neg x => do let a ← eval f x; some (val (P - a.v) (a.z.map (- ·)))
    | .mul x y => two x y fun a b => some (prod a b)
    | .div x y | .frac x y => quot x y
    | .minm xs => do some (mix 6 (← xs.mapM fun x => (eval f x).map (·.v)))
    | .maxm xs => do some (mix 7 (← xs.mapM fun x => (eval f x).map (·.v)))
    | .tuple [x] => eval f x
    | .tuple xs => do some (mix 8 (← xs.mapM fun x => (eval f x).map (·.v)))
    | .app g args => do
      let ys ← args.mapM (eval f)
      let vs := ys.map (·.v)
      match g, ys with
      -- (`(n(n+1))^2`: the marker of a bracket)
      | .id (64 :: c), [y] => if c == w!"paren" then some y else some (mix (code c) vs)
      | .id c, _ => some (mix (code c) vs)
      | .sub _ _, _ | .sup _ _, _ | .hat _, _ | .app _ _, _ => do some (mix 5 ((← eval f g).v :: vs))
      -- (`n(n+1)` with a number for `n`: a product)
      | _, [y] => do some (prod (← eval f g) y)
      | _, _ => none
    | _ => none

/-- Whether the letter `v` stands in subscripts and in arguments of functions only. -/
def indexOnly (v : Codes) : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m =>
    let go := indexOnly v f
    match m with
    | .num _ => true
    | .id n => n != v
    | .sub b _ => go b
    | .sup b e => go b && go e
    | .hat x | .abs x | .neg x => go x
    | .add x y | .minus x y | .mul x y | .div x y | .frac x y => go x && go y
    | .app (.id (64 :: _)) args => args.all go
    | .app (.id g) _ => g != v
    | .app g args => go g && args.all go
    | .tuple xs => xs.all go
    | _ => false

end Sample

/-- Is `t` an ellipsis (`\cdots`, `\dots`, `\ldots`)? -/
def isDots (t : MTok) : Bool := match t with | .cmd n => wDots.contains n | _ => false

/-- The items of a formula: single tokens, and braced groups (a group of one token is
that token). -/
def items : Nat → List MTok → List (List MTok)
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, .lb :: ts =>
    match untilClose (ts.length + 1) 0 [] ts with
    | some (inner, after) => (if inner.length == 1 then inner else .lb :: inner ++ [.rb]) :: items f after
    | none => [.lb] :: items f ts
  | f + 1, t :: ts => [t] :: items f ts

/-- The inside of a braced group, or the tokens. -/
def unbrace (ts : List MTok) : List MTok :=
  match ts with
  | .lb :: r => match r.reverse with
    | .rb :: r' => r'.reverse
    | _ => ts
  | _ => ts

/-- The term that the item lists are instances of, item by item: the template, with the
index `v` where they differ, and the pairs of what stands there. -/
def antiUnifyItems (v : Codes) : Nat → List (List MTok × List MTok) →
    Option (List MTok × List (List MTok × List MTok))
  | 0, _ => none
  | _ + 1, [] => some ([], [])
  | f + 1, (p, q) :: rest => do
    let (t, ds) ← antiUnifyItems v f rest
    if p == q then some (p ++ t, ds) else
    match p, q with
    | .lb :: _, .lb :: _ =>
      let ia := items (p.length + 1) (unbrace p)
      let ib := items (q.length + 1) (unbrace q)
      if ia.length != ib.length then some ([.lb, .id v, .rb] ++ t, (p, q) :: ds) else do
      let (t', ds') ← antiUnifyItems v f (ia.zip ib)
      some ([.lb] ++ t' ++ [.rb] ++ t, ds' ++ ds)
    | _, _ => some ([.lb, .id v, .rb] ++ t, (p, q) :: ds)

/-- The term that `a` and `b` are instances of: the template, with the index `v` where they
differ, and the pairs of what stands there in `a` and in `b`. -/
def antiUnify (v : Codes) (a b : List MTok) : Option (List MTok × List (List MTok × List MTok)) :=
  let ia := items (a.length + 1) a
  let ib := items (b.length + 1) b
  if ia.length != ib.length then some ([.lb, .id v, .rb], [(a, b)])
  else antiUnifyItems v (2 * (a.length + b.length) + 4) (ia.zip ib)

/-- The depth of brackets before each token. -/
def depths (ts : List MTok) : List Int :=
  (ts.foldl (fun (acc : List Int × Int) t =>
    let d := acc.2
    let d' := match t with
      | .lb | .setl | .sym 40 | .sym 91 | .begin _ => d + 1
      | .rb | .setr | .sym 41 | .sym 93 | .finish _ => d - 1
      | _ => d
    (d :: acc.1, d')) ([], 0)).1.reverse

/-- Whether the operand `m` of an operation symbol, read from the tokens `ts` without parentheses, leaves open where it ends: a quotient with a slash, a
composition or an intersection; on the left of the symbol also a function name without parentheses and a big operator (`\sin x\star y`,
`\sum_ix_i\star y`). -/
def openOperand (left : Bool) (m : MT) (ts : List MTok) : Bool :=
  let tops := (ts.zip (depths ts)).filterMap fun (t, d) => if d == 0 then some t else none
  let rec signs : Nat → MT → Bool
    | 0, _ => false
    | f + 1, m => match m with
      | .div _ _ => tops.contains (.sym 47)
      | .mul a b => signs f a || signs f b
      | .app (.id s) [_, _] => (s == w!"\\cap" && tops.contains (.cmd w!"cap")) || (s == w!"\\circ" && tops.contains (.cmd w!"circ"))
      | _ => false
  -- (what stands behind the scripts of a name)
  let rec behind : Nat → List MTok → List MTok
    | 0, ts => ts
    | f + 1, ts => match ts with
      | .sym 94 :: r | .sym 95 :: r => match r with
        | .lb :: r' => behind f (r'.drop (((r'.zip (depths r')).takeWhile fun (t, d) => !(t == .rb && d == 0)).length + 1))
        | _ :: r' => behind f r'
        | [] => []
      | _ => ts
  let bigs : List Codes := [w!"sum", w!"prod", w!"lim", w!"limsup", w!"liminf", w!"bigcup", w!"bigcap", w!"bigsqcup", w!"bigoplus", w!"bigotimes"]
  let ranges : List Codes := [w!"max", w!"min", w!"sup", w!"inf"]
  let rec named : Nat → List MTok → Bool
    | 0, _ => false
    | f + 1, ts => match ts with
      | .cmd n :: r =>
        if bigs.contains n then true
        else if wFunctions.contains n || ranges.contains n then
          let r := behind (r.length + 1) r
          if r.head? == some (.sym 40) || (ranges.contains n && r.head? == some .setl) then named f r else true
        else named f r
      | t :: r =>
        -- (past a group in brackets)
        if t == .lb || t == .setl || t == .sym 40 || t == .sym 91 then
          named f (r.drop (((r.zip (depths r)).takeWhile fun (_, d) => d ≥ 0).length))
        else named f r
      | [] => false
  signs (ts.length + 1) m || (left && named (ts.length + 1) ts)

/-- The general term and the bounds of `a ⋯ b`, with a fresh index: the place where the two differ. -/
def instances (all a b : List MTok) : Option (Codes × List MTok × List MTok × List MTok) := do
  let ids := all.filterMap fun t => match t with | .id c => some c | _ => none
  let v ← [w!"i", w!"j", w!"l", w!"r", w!"s", w!"t"].find? (!ids.contains ·)
  let (tmpl, ds) ← antiUnify v a b
  let (lo, hi) ← ds.head?
  let lo := unbrace lo
  let hi := unbrace hi
  if lo.isEmpty || hi.isEmpty || !ds.all (fun (p, q) => unbrace p == lo && unbrace q == hi) then none else
  some (v, tmpl, lo, hi)

/-- The inside of a formula that is one pair of parentheses. -/
def unparen (ts : List MTok) : List MTok :=
  match ts with
  | .sym 40 :: r => match r.reverse with
    | .sym 41 :: r' => if (depths r'.reverse).all (0 ≤ ·) then r'.reverse else ts
    | _ => ts
  | _ => ts

/-- The number that the digits name. -/
def numOf (ts : List MTok) : Option Nat :=
  if ts.isEmpty then none else ts.foldlM (fun n t => match t with | .digit d => some (10 * n + d) | _ => none) 0

def numToks (n : Nat) : List MTok := (Nat.toDigits 10 n).map fun c => .digit (c.toNat - 48)

def isLetter (t : MTok) : Bool := match t with
  | .id [_] => true
  | .cmd n => greekNames.contains n
  | _ => false

/-- An index in its simplest form: a letter, a number, `n+1`, `n-1`. -/
def simpleIndex (ts : List MTok) : Bool := (numOf ts).isSome || match ts with
  | [t] => isLetter t
  | t :: .sym s :: r => isLetter t && (s == 43 || s == 45) && (numOf r).isSome
  | _ => false

/-- What terms with an ellipsis are: how many of the terms before the dots belong to them (from the last one
back), the general term `tmpl` with its index `v`, and the first and the last index. `down`: they are written
from the last index to the first (`n+(n-1)+\dots+1`). -/
structure Pattern where
  count : Nat
  v : Codes
  tmpl : List MTok
  lo : List MTok
  hi : List MTok
  down : Bool

/-- The index at which `t` is an instance of the general term `tmpl` that `a` is one of. -/
def instanceIndex (v : Codes) (tmpl t a : List MTok) : Option (List MTok) := do
  let (tmpl', ds) ← antiUnify v t a
  let (p, _) ← ds.head?
  if tmpl' == tmpl && ds.all (fun d => unbrace d.1 == unbrace p) then some (unparen (unbrace p)) else none

/-- Terms `shown, …, last` by the general term of which the last one before the dots and `last` are
instances. The terms before are its values at the indices before, or they are other terms (`y+x_1+\dots+x_n`).
`isSet`: of `\{…\}`, where one term before the dots is enough to say that the integers are meant. -/
def patternEnds (parse : List MTok → Option MT) (isSet : Bool) (all : List MTok) (shown : List (List MTok)) (last : List MTok) :
    Option Pattern := do
  let a ← shown.getLast?
  let (v, tmpl, lo, hi) ← instances all a last
  let lo := unparen lo
  let hi := unparen hi
  let bare := tmpl == [.lb, .id v, .rb]
  let prev := shown.dropLast.reverse
  let t ← parse tmpl
  let l ← parse lo
  let _ ← parse hi
  let value (m : MT) : Option Nat := (Sample.eval 64 m).map (·.v)
  let back (down : Bool) (m : Nat) : MT := match l with
    | .num k => if down then .num (k + m) else if m ≤ k then .num (k - m) else .neg (.num (m - k))
    | _ => if down then .add l (.num m) else .minus l (.num m)
  let same (down : Bool) (x : List MTok × Nat) : Bool :=
    (match (parse x.1).bind value, value (MT.substId v (back down (x.2 + 1)) 64 t) with
      | some p, some q => p == q
      | _, _ => false) ||
    -- (a term without a value here: by its index)
    (match numOf lo, (instanceIndex v tmpl x.1 a).bind numOf with
      | some k, some i => i == k + x.2 + 1 && down || i + x.2 + 1 == k && !down
      | _, _ => false)
  let count (down : Bool) : Nat := (prev.zipIdx.takeWhile (same down)).length
  let down : Bool := match numOf lo, numOf hi with
    | some k, some m => m < k
    | none, some _ => true
    | _, none => !prev.isEmpty && count false == 0 && count true > 0
  let c := count down
  -- (a term before that is one of the same kind and not the next one: another step)
  if (prev[c]?).any fun p => bare || (instanceIndex v tmpl p a).isSome then none
  -- (one term before the dots does not show the step: `1+\dots+n^2`)
  if c == 0 && !isSet && !(simpleIndex lo && simpleIndex hi) && !(Sample.indexOnly v 64 t) &&
      !((numOf lo).isNone && simpleIndex lo && hi.all fun x => isDigitTok x || isLetter x || x == .sym 43 || x == .sym 45) then none
  let first : List MTok ← if c == 0 then some lo else match numOf lo with
    | some k => if down then some (numToks (k + c)) else if c ≤ k then some (numToks (k - c)) else none
    | none => some (((prev[c - 1]?).bind fun p => instanceIndex v tmpl p a).getD (lo ++ [.sym (if down then 43 else 45)] ++ numToks c))
  some (if down then ⟨c + 1, v, tmpl, hi, first, true⟩ else ⟨c + 1, v, tmpl, first, hi, false⟩)

/-- Terms `shown, …, last` (two at least before the dots) by a term that is the general one: the last one,
`1+3+5+\dots+(2n-1)`, with a letter that the others do not have, or the first one, `n^2+(n-1)^2+\dots+1`. -/
def patternTerm (parse : List MTok → Option MT) (all : List MTok) (shown : List (List MTok)) (last : List MTok) :
    Option Pattern := do
  if shown.length < 2 then none
  let value (m : MT) : Option Nat := (Sample.eval 64 m).map (·.v)
  let ids := all.filterMap fun t => match t with | .id c => some c | _ => none
  let v ← [w!"i", w!"j", w!"l", w!"r", w!"s", w!"t"].find? (!ids.contains ·)
  let vals ← shown.mapM fun t => (parse t).bind value
  let own (g : List MTok) (others : List (List MTok)) : Option Codes :=
    match (g.filterMap fun t => match t with | .id [c] => some [c] | _ => none).eraseDups.filter fun c => !others.any (·.contains (.id c)) with
    | [n] => some n
    | _ => none
  let general (g : List MTok) (n : Codes) : List MTok := g.map fun t => if t == .id n then .id v else t
  let up : Option Pattern := do
    let n ← own last shown
    let t ← parse last
    let at_ (k : Nat) : Option Nat := value (MT.substId n (.num k) 64 t)
    let [k] := [0, 1, 2, 3].filter fun k => vals.zipIdx.all fun (x, i) => at_ (k + i) == some x | none
    some ⟨shown.length, v, general last n, numToks k, [.id n], false⟩
  up <|> do
    let g ← shown.head?
    let n ← own g [last]
    let t ← parse g
    let x ← (parse last).bind value
    if !(vals.zipIdx.all fun (x, i) => value (MT.substId n (.minus (.id n) (.num i)) 64 t) == some x) then none
    let [k] := [0, 1, 2, 3].filter fun k => value (MT.substId n (.num k) 64 t) == some x | none
    some ⟨shown.length, v, general g n, numToks k, [.id n], true⟩

/-- Whether `next`, the term after the last one, agrees with the general term: it is another term
(`x_1+\dots+x_n+y`), or the one with the next index (`x_1+\dots+x_{n-1}+x_n`). `x_{2n-1}+\dots+x_3+x_1` shows
other steps. -/
def followsLast (parse : List MTok → Option MT) (p : Pattern) (last next : List MTok) : Bool :=
  let bare := p.tmpl == [.lb, .id p.v, .rb]
  let near := (numOf (unparen next)).isSome || next.any fun t => isLetter t && last.contains t
  if bare && !near then true else
  match instanceIndex p.v p.tmpl next last with
  | none => true
  | some i =>
    let value (m : MT) : Option Nat := (Sample.eval 64 m).map (·.v)
    let l := if p.down then p.lo else p.hi
    match parse i, parse l with
    | some i, some l => match value i, value (if p.down then .minus l (.num 1) else .add l (.num 1)) with
      | some a, some b => a == b
      | _, _ => false
    | _, _ => false

/-- What the terms `shown`, the dots and `last` are, if the terms written show it. `comm`: the order of the
terms does not matter (a sum, a set). `next`: the term after `last`. -/
def pattern (parse : List MTok → Option MT) (isSet comm : Bool) (all : List MTok) (shown : List (List MTok)) (last : List MTok)
    (next : Option (List MTok) := none) : Option Pattern := do
  let p ← patternEnds parse isSet all shown last <|> patternTerm parse all shown last
  -- (one term before the dots does not show the step; one after the last term may)
  if p.count == 1 && next.any fun t => !followsLast parse p last t then none
  -- (a product from the last factor to the first one: of numbers)
  if p.down && !comm && p.tmpl.any (fun t => isLetter t && t != .id p.v) then none
  some p

/-- The variables of a quantifier, `x,y\in`: their names and the tokens after `\in`. -/
def quantVars : List MTok → Option (List Codes × List MTok)
  | .id v :: .sym 44 :: rest => do let (vs, r) ← quantVars rest; some (v :: vs, r)
  | .id v :: .cmd i :: rest => if i == w!"in" then some ([v], rest) else none
  | _ => none

/-- The quantifier that a condition of a set begins with, `\exists e\in`, `\forall x,y\in`: whether it is about all, its variables
and the tokens after `\in`. -/
def quantHead : List MTok → Option (Bool × List Codes × List MTok)
  | .cmd q :: rest => if q == w!"forall" || q == w!"exists" then (quantVars rest).map fun (vs, r) => (q == w!"forall", vs, r) else none
  | _ => none

/-- The quantifier after a condition of a set, `v\in e\text{ for some }e\in F`, `f(x,y)>0\ \forall y\in B`. -/
def quantAfter : List MTok → Option (Bool × List Codes × List MTok)
  | .text p :: .text q :: rest =>
    if p != w!"for" then none
    else if q == w!"some" then (quantVars rest).map fun (vs, r) => (false, vs, r)
    else if q == w!"all" || q == w!"every" || q == w!"each" then (quantVars rest).map fun (vs, r) => (true, vs, r)
    else none
  | .cmd q :: rest => if q == w!"forall" then (quantVars rest).map fun (vs, r) => (true, vs, r) else none
  | _ => none

/-- The conditions of a set as the body of a quantifier. -/
def condBody : List MT → MT
  | [c] => c
  | cs => .conj cs

/-- The terms of a sum without bounds, `\sum a_n`, as a map of the index that the sum binds: the one letter that stands as an index in them. Where there is none or
several (`\sum c_ka_n`), the terms alone. -/
def seriesTerms (body : MT) : MT :=
  let rec indices : Nat → MT → List Codes
    | 0, _ => []
    | f + 1, m => match m with
      | .sub (.id _) (.id i) => [i]
      | .add x y | .minus x y | .mul x y | .div x y | .frac x y | .sup x y => indices f x ++ indices f y
      | .neg x | .abs x => indices f x
      | .app _ xs => xs.flatMap (indices f)
      | _ => []
  match (indices 30 body).eraseDups with
  | [v] => .mapsto (.id v) body
  | _ => body

/-- One structurally recursive parser with explicit modes (kernel-reducible). -/
def run : Nat → Mode → List MTok → R
  | 0, _, _ => none
  | f + 1, .top, ts => do
    let (x, rest) ← run f (.additive false) ts
    match rest with
    | .cmd n :: rest' =>
      if n == w!"mapsto" then
        let (b, rest'') ← run f .top rest'
        some (.mapsto x b, rest'')
      else if n == w!"to" then none
      else chainRest f x [] rest
    | _ => chainRest f x [] rest
  | f + 1, .additive bar, ts => do
    let (x, rest) ← run f (.product bar) ts
    let r ← addRest f bar x rest
    -- (`x\star y+z`: the first operand of a sum, an operation symbol without parentheses. `-x\sqcup y`: the sign of `x` or of the whole)
    let sum : Bool := rest.head? == some (.sym 43) || rest.head? == some (.sym 45)
    let minus : Bool := ts.head? == some (.sym 45) && rest.head? == some (.cmd w!"sqcup")
    if minus then addRest f bar (.app (.id w!"@opchain") [x]) rest
    else if r.2.length < rest.length && (opApp x || (sum && meetApp x)) then addRest f bar (markOp x (ts.take (ts.length - rest.length)) sum) rest
    else some r
  | f + 1, .product bar, ts => do
    let (x, rest) ← run f (.factor bar) ts
    let (x, rest) ← mulRest f bar x rest
    -- `x\star y`: an operation symbol of the article between two products
    let own : Bool := match rest with | .cmd n :: _ => opSyms.contains n | _ => false
    opRest f bar (if own && openOperand true x (ts.take (ts.length - rest.length)) then .app (.id w!"@opchain") [x] else x) rest
  | f + 1, .factor bar, ts =>
    match ts with
    | .sym 45 :: rest => do
      let (x, rest') ← run f (.product bar) rest
      -- (`-x\star y`: the sign of `x` or of the whole)
      some (.neg (markOp x (rest.take (rest.length - rest'.length)) true), rest')
    -- a unary plus, as in the upper sign of `\pm1`
    | .sym 43 :: rest => run f (.product bar) rest
    | _ => do
      let (x, rest) ← run f (.atom bar) ts
      run f (.postfix bar x) rest
  | f + 1, .postfix bar x, ts =>
    match ts with
    -- `f'`: the derivative, written as the superscript `'`
    | .sym 39 :: rest => run f (.postfix bar (.sup x (.id [39]))) rest
    -- `n!`
    | .sym 33 :: rest => run f (.postfix bar (.app (.id w!"@factorial") [x])) rest
    | .sym 94 :: rest => do
      -- `C^{\ast k}`, `C^{*k}`: a star before the exponent is the power of a product other
      -- than the product of numbers (the Markov power of a copula, in `unitsquare`)
      -- `f^\prime`, `f^{\prime\prime}`: the derivatives, as `f'`, `f''`
      let primes : Option (Nat × List MTok) := match rest with
        | .cmd p :: more => if p == w!"prime" then some (1, more) else none
        | .lb :: more =>
          let ps := more.takeWhile (· == .cmd w!"prime")
          match more.drop ps.length with
          | .rb :: more' => if ps.length ≥ 1 then some (ps.length, more') else none
          | _ => none
        | _ => none
      if let some (k, r) := primes then
        run f (.postfix bar ((List.range k).foldl (fun m _ => MT.sup m (.id [39])) x)) r else
      let starred : Option (MT × List MTok) := match rest with
        | .lb :: star :: more =>
          let isStar := match star with | .sym 42 => true | .cmd c => c == w!"ast" | _ => false
          if isStar && more.head? != some .rb then do
            let (e, r1) ← run f .top more
            let r2 ← expect .rb r1
            some (.app (.id w!"@mpow") [x, e], r2)
          else none
        | _ => none
      if let some (m, r) := starred then run f (.postfix bar m) r else
      let (e, rest') ← run f .group rest
      run f (.postfix bar (.sup x e)) rest'
    | .sym 95 :: rest =>
      -- `\mathbb{R}_+`, `\mathbb{R}_{>0}`, `\mathbb{R}_{\ge0}`
      match (if isReals x then realsSub rest else if isNats x then natsSub rest else none) with
      | some (name, rest') => run f (.postfix bar (.id name)) rest'
      | none => do
      let (i, rest') ← run f .group rest
      -- `T^0_q` is `T_q^0`, as typeset, and `\widehat S_s` is the hat of `S_s`
      let x' := match x with
        | .sup b e => MT.sup (.sub b i) e
        | .hat b => MT.hat (.sub b i)
        | _ => .sub x i
      run f (.postfix bar x') rest'
    -- `K[x]`, `R[t]`: the ring of polynomials over `K` in a letter (of a capital letter, the
    -- name of a ring)
    | .sym 91 :: .id v :: .sym 93 :: rest =>
      match x with
      | .id k =>
        if k.length == 1 && (k.head?.all fun c => 65 ≤ c && c ≤ 90) && v.length == 1 && (v.head?.all fun c => 97 ≤ c && c ≤ 122) then
          run f (.postfix bar (.app (.id w!"@polyring") [x, .id v])) rest
        else some (x, ts)
      | _ => some (x, ts)
    | .sym 40 :: rest =>
      if !appHead x then
        -- (`(f+g)(x)`, `(fg)(0)`: of functions the value there, `Elab.valueAt`, and of numbers a product. The letter is marked, for
        -- the formula does not say otherwise that it stands in parentheses: `(f+g)c` is no value)
        match (if compound x then bareArg rest else none) with
        | none => some (x, ts)
        | some (inner, rest') => match run f .top inner with
          | some (t, []) =>
            if !bareAtom t then some (x, ts) else
            let t := MT.app (.id w!"@paren") [t]
            match rest' with
            | .sym 94 :: _ => match run f (.postfix bar t) rest' with
              | some (y, r) => some (.mul x y, r)
              | none => some (x, ts)
            | _ => run f (.postfix bar (.mul x t)) rest'
          | _ => some (x, ts)
      else do
        let (m, rest') ← run f (.list 41 []) rest
        match m with
        | .conj as => run f (.postfix bar (.app x as)) rest'
        | _ => none
    | _ => some (x, ts)
  | f + 1, .atom _, ts =>
    match ts with
    | .digit d :: rest => run f (.number d) rest
    | .id n :: rest =>
      -- `\mathbb{E}_C[e]`, `P_C(φ)`: the expectation of `e` and the probability of `φ` for
      -- a sample of independent observations `(U_i,V_i)` with the distribution function `C`
      -- (the letters `U`, `V` are the two sequences of the sample)
      let sample : Option (MT × List MTok) :=
        if n == w!"\\mathbb{E}" || n == w!"\\mathbb{P}" || n == [80] then
          match rest with
          | .sym 95 :: r1 => do
            let (c, r2) ← run f .group r1
            let isE := n == w!"\\mathbb{E}"
            let r3 ← expect (.sym (if isE then 91 else 40)) r2
            let (body, r4) ← run f .top r3
            let r5 ← expect (.sym (if isE then 93 else 41)) r4
            -- (a probability is of a condition)
            let cond := match body with
              | .chain .. | .land .. | .lor .. | .lnot .. => true
              | _ => false
            if !isE && !cond then none else
            some (.app (.id (if isE then w!"@sexp" else w!"@sprob"))
              [c, .mapsto (.tuple [.id [85], .id [86]]) body], r5)
          -- `\mathbb{E}[e]`: the expectation for the random pair of the result
          | .sym 91 :: r1 =>
            if n != w!"\\mathbb{E}" then none else do
            let (body, r2) ← run f .top r1
            let r3 ← expect (.sym 93) r2
            some (.app (.id w!"@rexp") [body], r3)
          | _ => none
        else none
      -- `E[X]`, `\mathrm{E}[X^2]`: the expectation (the brackets are no application)
      let bracketE : Option (MT × List MTok) :=
        if !(n == [69] || n == w!"\\mathrm{E}" || n == w!"\\operatorname{E}") then none else
        match rest with
        | .sym 91 :: r1 => do
          let (body, r2) ← run f .top r1
          let r3 ← expect (.sym 93) r2
          some (.app (.id w!"@expect") [body], r3)
        | _ => none
      match sample <|> bracketE with
      | some r => some r
      | none => some (ownTerm n, rest)
    | .sym 40 :: rest =>
      (do
        let (m, rest') ← run f (.list 41 []) rest
        match m with
        | .conj [x] =>
          -- A subscript after a closing parenthesis belongs to the whole
          -- power. The postfix rule for ungrouped scripts would move it
          -- inside the power, changing the term of a sequence.
          match x, rest' with
          | .sup .., .sym 95 :: more => do
            let (i, tail) ← run f .group more
            some (.sub x i, tail)
          | _, _ => some (bracketed x rest', rest')
        | .conj xs => some (.tuple xs, rest')
        | _ => none) <|>
      (do
        -- `(a,b]`
        let (a, r1) ← run f (.additive false) rest
        let r2 ← expect (.sym 44) r1
        let (b, r3) ← run f (.additive false) r2
        let r4 ← expect (.sym 93) r3
        some (.ival a b true false, r4))
    | .sym 91 :: rest => (do
      -- `[G:H]`, `[L:K]`: the index of a subgroup, the degree of a field extension
      let (a, r1) ← (match rest with | .id x :: r => some (MT.id x, r) | _ => none)
      let r2 ← expect (.sym 58) r1
      let (b, r3) ← (match r2 with | .id x :: r => some (MT.id x, r) | _ => none)
      let r4 ← expect (.sym 93) r3
      some (.app (.id w!"@bracket") [a, b], r4)) <|> do
      let (a, r1) ← run f (.additive false) rest
      let r2 ← expect (.sym 44) r1
      let (b, r3) ← run f (.additive false) r2
      match r3 with
      | .sym 93 :: r4 =>
        -- (`[0,\infty]`: the extended nonnegative real numbers, the identifier of a symbol that a
        -- vocabulary may name; an interval with a closed infinite end is no set of numbers;
        -- `[-\infty,\infty]`: the extended real numbers, the same way)
        match a, b with
        | .num 0, .id n => if n == w!"\\infty" then some (.id w!"[0,\\infty]", r4) else some (.interval a b, r4)
        | .neg (.id m), .id n =>
          if m == w!"\\infty" && n == w!"\\infty" then some (.id w!"[-\\infty,\\infty]", r4)
          else some (.interval a b, r4)
        | _, _ => some (.interval a b, r4)
      | .sym 41 :: r4 => some (.ival a b false true, r4)
      | _ => none
    -- `|x|`; inside bars, a bar where an operand begins opens another (`||x|-|y||`)
    | .sym 124 :: rest => do
        let (x, r1) ← run f (.additive true) rest
        let r2 ← expect (.sym 124) r1
        some (.abs x, r2)
    | .lb :: rest => do
      let (x, r1) ← run f .top rest
      let r2 ← expect .rb r1
      -- (`{(x(y+1))}^2`: the exponent is of what the parentheses hold, as without the braces)
      some (if inOnePair (rest.take (rest.length - r1.length)) then bracketed x r2 else x, r2)
    | .setl :: rest =>
      setBuilder f rest <|>
      (do
        -- `\{1,\dots,n\}`, `\{0,1,\ldots,n\}`: the integers from the first to the last;
        -- `\{x_1,\dots,x_n\}`, `\{2,4,\dots,2n\}`: the values of the general term (`pattern`)
        let (inner, r1) ← untilSetr (rest.length + 1) 0 [] rest
        let parts := topCommas (inner.length + 1) 0 [] inner []
        let dots (t : List MTok) : Bool := match t with | [d] => isDots d | _ => false
        if parts.length < 3 || !(parts[parts.length - 2]?).any dots then none
        let parse (ts : List MTok) : Option MT := match run f (.additive false) ts with
          | some (m, []) => some m
          | _ => none
        let shown := parts.take (parts.length - 2)
        let p ← pattern parse true true inner shown (← parts.getLast?)
        if p.count != shown.length then none
        let lo ← parse p.lo
        let hi ← parse p.hi
        let over (v : Codes) : MT := .setOf (.id v) (.id w!"\\mathbb{Z}") [.chain lo [(.le, .id v), (.le, hi)]]
        let t ← parse p.tmpl
        some (if p.tmpl == [.lb, .id p.v, .rb] then over intervalVar else .image t p.v (over p.v), r1)) <|>      (do
        -- a finite set `\{0,2\}`
        let (m, r1) ← run f (.list 125 []) rest
        match m with
        | .conj [x] => match x with
          -- a set of one number or name, `\{1\}` (a subscript `F_{\{1\}}`)
          | .num _ | .id _ => some (.finset [x], r1)
          | _ => none
        | .conj xs => if xs.length ≥ 2 then some (.finset xs, r1) else none
        | _ => none) <|>
      (do
        -- one term in braces
        let (x, r1) ← run f .top rest
        let r2 ← expect .setr r1
        match x with
        -- (braces around a pair are a set: `\{(0,0)\}`)
        | .tuple [a, b] => some (.finset [.tuple [a, b]], r2)
        -- (a condition in braces: the event, `P(\{X>0\})`)
        | .chain .. | .land .. | .lor .. | .lnot .. | .limp .. | .liff .. | .quant .. => some (bracketed x r2, r2)
        -- the set with this element, `\{a+1\}`; where braces are parentheses, the tokens have parentheses (`braceToks`)
        | _ => some (.finset [x], r2))
    | .cmd n :: rest =>
      if n == w!"frac" then do
        let (a, r1) ← run f .group rest
        let (b, r2) ← run f .group r1
        some (.frac a b, r2)
      else if n == w!"widehat" || n == w!"hat" then do
        let (a, r1) ← run f .group rest
        some (.hat a, r1)
      -- `\overline{z+w}`, `\bar{…}` over a term that is no single symbol: the decoration of
      -- its value (the conjugate of a complex number), as of a variable
      else if (n == w!"overline" || n == w!"bar") && (match rest with | .lb :: _ => true | _ => false) then do
        let (a, r1) ← run f .group rest
        some (.app (.id ([92] ++ n)) [a], r1)
      else if n == w!"sqrt" then
        match rest with
        | .sym 91 :: r => do
          -- `\sqrt[3]{x}`
          let (k, r1) ← run f (.additive false) r
          let r2 ← expect (.sym 93) r1
          let (a, r3) ← run f .group r2
          some (.sup (asFactor a) (.frac (.num 1) k), r3)
        | _ => do
          let (a, r1) ← run f .group rest
          some (.sup (asFactor a) (.frac (.num 1) (.num 2)), r1)
      -- (`\deg_G(v)`: a name with a subscript is a symbol of the article, not the function)
      -- `\angle ABC`: the angle at `B`, of three points (letters)
      else if n == w!"angle" && (match rest with
          | .id [a] :: .id [b] :: .id [c] :: _ => [a, b, c].all fun k => 65 ≤ k && k ≤ 90
          | _ => false) then
        match rest with
        | .id a :: .id b :: .id c :: r => some (.app (.id w!"\\angle") [.id a, .id b, .id c], r)
        | _ => none
      -- `\angle A`: the angle of a triangle at its vertex `A` (one capital letter)
      else if n == w!"angle" && (match rest with
          | .id [a] :: r => 65 ≤ a && a ≤ 90 && (match r with | .id _ :: _ => false | _ => true)
          | _ => false) then
        match rest with
        | .id a :: r => some (.app (.id w!"\\angle") [.id a], r)
        | _ => none
      -- `$\sin$`, `\exp\circ f`: the function itself
      else if [w!"exp", w!"log", w!"ln", w!"sin", w!"cos", w!"tan"].contains n &&
          (rest.isEmpty || rest.head? == some (.cmd w!"circ")) then
        let name := if n == w!"ln" then w!"log" else n
        some (.id ([92] ++ name), rest)
      else if wFunctions.contains n && rest.head? != some (.sym 95) then do
        -- `\exp(x)`, `\log x`, `\sin^2 x` (the square of `\sin x`)
        let (pow, r1) ← match rest with
          | .sym 94 :: r => do let (e, r') ← run f .group r; some (some e, r')
          | r => some (none, r)
        let (args, r2) ← match r1 with
          | .sym 40 :: r => do
            let (m, r') ← run f (.list 41 []) r
            match m with
            | .conj [x] => some ([x], r')
            -- (several arguments: a symbol of the article with this name, `\deg(v,G)` for
            -- `\deg_G(v)`)
            | .conj xs => if xs.length > 1 && pow.isNone then some (xs, r') else none
            | _ => none
          | r => do
            let (x0, r') ← run f (.atom false) r
            let (x, r'') ← run f (.postfix false x0) r'
            -- (`\log xy`, `\sin 2x`: does the function take the next factor? marked, and not read)
            let more := openArg x && !ownFactor r'' && (match r'' with | t :: _ => startsFactor t | [] => false) &&
              (run f (.atom false) r'').isSome
            -- (`\log x/y`: the logarithm of the quotient, or a quotient? marked, and not read. A function name after the slash, `\log x/\log y`,
            -- begins a term of its own, and so does the letter of the argument, `\sin x/x`)
            let quotient := openArg x && !measures.contains n && !namesArgument x (r''.drop 1) && (match r'' with
              | .sym 47 :: .cmd m :: _ => !wFunctions.contains m
              | .sym 47 :: _ => true
              | _ => false)
            some ([if more then .app (.id w!"@openarg") [x] else if quotient then .app (.id w!"@openquot") [x] else x], r'')
        let name := if n == w!"ln" then w!"log" else n
        let app := MT.app (.id ([92] ++ name)) args
        -- (`\sin^{-1}(x)`: the inverse function or the reciprocal? marked, and not read)
        some (match pow with
          | some (.neg _) => .app (.id w!"@fninv") [app]
          | some e => .sup app e
          | none => app, r2)

      else if n == w!"sum" || n == w!"prod" then
        (do
          -- `\sum_{i,j=1}^{n} e`: the sum over each of the letters, from the first number to
          -- the last
          let .sym 95 :: r := rest | none
          let (parts, r1) ← subParts r
          if parts.length < 2 then none
          let vs ← parts.dropLast.mapM fun p => match p with | [.id v] => some v | _ => none
          let (lastM, restL) ← run f .top (parts.getLast?.getD [])
          if !restL.isEmpty then none
          let .chain (.id vl) [(.eq, lo)] := lastM | none
          let r2 ← expect (.sym 94) r1
          let (hi, r3) ← run f .group r2
          let (body, r4) ← run f (.product false) r3
          some ((vs ++ [vl]).foldr (fun v acc => MT.bigop (n == w!"sum") v lo hi acc) body, r4))
        <|> (match rest with
        | .sym 95 :: r => do
          -- `\sum_{j=1}^{3} e`
          let (b, r1) ← run f .group r
          let r2 ← expect (.sym 94) r1
          let (hi, r3) ← run f .group r2
          match b with
          | .chain (.id v) [(.eq, lo)] => do
            let (body, r4) ← run f (.product false) r3
            -- (`\sum_{i=1}^n x_i^2\sum_{i=1}^n y_i^2`: a second sum over the same index ends the
            -- first, a product of two sums)
            match body with
            | .mul a b@(.bigop _ v' _ _ _) =>
              if v' == v then some (.mul (.bigop (n == w!"sum") v lo hi a) b, r4)
              else some (.bigop (n == w!"sum") v lo hi body, r4)
            | _ => some (.bigop (n == w!"sum") v lo hi body, r4)
          | _ => none
        | _ => none)
      <|> (do
        -- `\sum_{d\mid n} e`, `\prod_{d\mid n} e`: over the positive divisors of `n`
        let .sym 95 :: r := rest | none
        let (b, r1) ← run f .group r
        let .chain (.id v) [(.dvd, nm)] := b | none
        if r1.head? == some (.sym 94) then none
        let (body, r2) ← run f (.product false) r1
        some (.app (.id (if n == w!"sum" then w!"@sumdiv" else w!"@proddiv")) [nm, .mapsto (.id v) body], r2))
      <|> (do
        -- `\sum a_n`, `\sum_n a_n`: the series of a sequence's terms, without bounds (read
        -- where the start of the index does not matter: `$\sum a_n$ converges`)
        if n != w!"sum" then none
        match rest with
        | .sym 95 :: r => do
          let (b, r1) ← run f .group r
          let .id v := b | none
          if r1.head? == some (.sym 94) then none
          let (body, r2) ← run f (.product false) r1
          some (.app (.id w!"@sumall") [.mapsto (.id v) body], r2)
        | .sym 94 :: _ | [] => none
        | r => do
          let (body, r2) ← run f (.product false) r
          some (.app (.id w!"@sumall") [seriesTerms body], r2))
      <|> (do
        -- `\sum_{x\in A} e`, `\prod_{x\in A} e`: over the elements of a finite set
        let .sym 95 :: r := rest | none
        let (b, r1) ← run f .group r
        let .chain (.id v) [(.mem, dom)] := b | none
        if r1.head? == some (.sym 94) then none
        let (body, r2) ← run f (.product false) r1
        some (.app (.id (if n == w!"sum" then w!"@sumin" else w!"@prodin")) [dom, .mapsto (.id v) body], r2))
      <|> (do
        -- `\sum_{S\subseteq A} e`: the sum over the subsets of a finite set
        let .sym 95 :: r := rest | none
        let (b, r1) ← run f .group r
        let .chain (.id v) [(.subset, dom)] := b | none
        if n != w!"sum" then none
        let (body, r2) ← run f (.product false) r1
        some (.app (.id w!"@sumsub") [dom, .mapsto (.id v) body], r2))
      <|> (do
        -- `\sum_{1\le i\le n} e`, `\sum_{\substack{1\le i\le n\\ φ}} e`, `\sum_{i\in A,\ φ} e`,
        -- `\sum_{1\le i<j\le n} e`: over the letter of the first condition, with all the
        -- conditions, as `\max_{…}` (`extrRange`), or over all letters between two bounds
        -- (`orderedLetters`); the set of these indices is finite where the sum is defined
        let .sym 95 :: r := rest | none
        let (parts, r1) ← subParts r
        if r1.head? == some (.sym 94) then none
        let conds ← parts.mapM fun p => do
          let (m, rest) ← run f .top p
          if rest.isEmpty then some m else none
        if (match conds with | [.id _] => true | _ => false) then none
        let op := if n == w!"sum" then w!"@sumin" else w!"@prodin"
        let ordered := orderedLetters conds
        if ordered.isNone && (extrRange conds).isNone then none
        let (body, r2) ← run f (.product false) r1
        if let some (lo, vs, rel, hi) := ordered then some (orderedSum op lo vs rel hi body, r2) else
        let (v, dom) ← extrRange conds
        -- (a letter that inequalities bound is an integer whatever its name, as the index of
        -- `\sum_{b=0}^{d-1}` is: a sum has no other reading)
        let dom := match conds with
          | .chain (.id _) [(.mem, _)] :: _ => dom
          | _ => MT.setOf (.id v) (.id w!"\\mathbb{Z}") conds
        some (.app (.id op) [dom, .mapsto (.id v) body], r2))
      else if n == w!"bigcap" || n == w!"bigcup" then
        -- `\bigcap_n U_n`, `\bigcup_{n=1}^{\infty} A_n`, `\bigcap_{n=1}^{N} U_n`: the
        -- intersection (union) of the terms of a sequence over its indices
        let op := if n == w!"bigcap" then w!"@bigcap" else w!"@bigcup"
        match rest with
        | .sym 95 :: r => do
          let (b, r1) ← run f .group r
          match b, r1 with
          | .id v, _ =>
            let (body, r2) ← run f (.product false) r1
            some (.app (.id op) [.id v, .num 0, .id w!"\\infty", body], r2)
          | .chain (.id v) [(.eq, lo)], .sym 94 :: r2 => do
            let (hi, r3) ← run f .group r2
            let (body, r4) ← run f (.product false) r3
            some (.app (.id op) [.id v, lo, hi, body], r4)
          -- `\bigcup_{i\in I} A_i`: over the elements of a set (or of a type) of indices
          | .chain (.id v) [(.mem, dom)], _ => do
            let (body, r2) ← run f (.product false) r1
            some (.app (.id op) [.id v, .text w!"in", dom, body], r2)
          | _, _ => none
        -- `\bigcup\mathcal{A}`: the union (intersection) of a set of sets
        | r => do
          let (arg, r2) ← run f (.product false) r
          some (.app (.id op) [.id w!"@S", .text w!"in", arg, .id w!"@S"], r2)
      else if n == w!"bigsqcup" then
        -- `\bigsqcup_{i\in I} A_i`: the disjoint union of a family over the elements of a type
        -- of indices (`Doc.newSigma`)
        match rest with
        | .sym 95 :: r => do
          let (b, r1) ← run f .group r
          match b with
          | .chain (.id v) [(.mem, dom)] => do
            let (body, r2) ← run f (.product false) r1
            some (.app (.id w!"@bigsqcup") [.id v, .text w!"in", dom, body], r2)
          | _ => none
        | _ => none
      else if n == w!"sup" || n == w!"inf" then
        let isSup := n == w!"sup"
        match rest with
        | .setl :: r =>
          (do
            let (m, r') ← run f (.list 125 []) r
            match m with
            | .conj xs => some (if isSup then .maxm xs else .minm xs, r')
            | _ => none) <|>
          (do
            let (st, r') ← setBuilder f r
            some (.bound isSup st, r'))
        | .sym 95 :: r => do
          -- `\sup_{x\in A} e`, `\sup_{0\le t<1} e`, `\sup_{t\ge0} e`, `\sup_{\substack{n\ge1\\ φ}} e`
          let (parts, r1) ← subParts r
          let conds ← parts.mapM fun p => do
            let (m, rest) ← run f .top p
            if rest.isEmpty then some m else none
          let (body, r2) ← run f (.product false) r1
          if let some im := extrImage conds body then some (.bound isSup im, r2) else
          let (v, dom) ← extrRange conds
          some (.bound isSup (.image body v dom), r2)
        | _ => do
          -- `\sup A` for a named set
          let (a, r1) ← run f (.atom false) rest
          some (.bound isSup a, r1)
      else if n == w!"lim" then
        match rest with
        | .sym 95 :: .lb :: .id v :: .cmd t :: r => do
          -- `\lim_{n\to\infty} a_n`, `\lim_{x\to0} f(x)`
          if t != w!"to" then none else
          let (target, r1) ← run f (.additive false) r
          let r2 ← expect .rb r1
          let (body, r3) ← run f (.product false) r2
          some (.limit v target body, r3)
        -- `\lim_n a_n`, `\lim_{n} a_n`: the index to infinity
        | .sym 95 :: .id v :: r | .sym 95 :: .lb :: .id v :: .rb :: r => do
          let (body, r1) ← run f (.product false) r
          some (.limit v (.id w!"\\infty") body, r1)
        | _ => do
          -- `\lim a_n`, `\lim(a_n+b_n)`: the limit of a sequence, the one index of its terms
          -- to infinity
          let (body, r1) ← run f (.product false) rest
          let [v] := (subLetters 50 body).eraseDups | none
          if !isIndexName v then none
          some (.limit v (.id w!"\\infty") body, r1)
      else if n == w!"binom" || n == w!"tbinom" || n == w!"dbinom" then do
        let (a, r1) ← run f .group rest
        let (b, r2) ← run f .group r1
        some (.app (.id w!"@binom") [a, b], r2)
      else if n == w!"@onevent" then do
        -- `On the event $φ$, we have $ψ$` (`Notation.onEvent`): `φ` implies `ψ` for all values
        -- of the two sequences `U`, `V` of a sample
        let (a, r1) ← run f .group rest
        let (b, r2) ← run f .group r1
        some (.app (.id w!"@son") [.mapsto (.tuple [.id [85], .id [86]]) (.limp a b)], r2)
      else if n == w!"@on" then do
        -- `$f\ge0$ on $D$` (`Natural.onStep`): the relation between the values at every point of `D`
        let (a, r1) ← run f .group rest
        let (b, r2) ← run f .group r1
        some (.app (.id w!"@on") [a, b], r2)
      else if n == w!"lVert" then
        (do
          -- `\lVert T|_{A}\rVert`: the norm of an operator on a class of functions
          let (inner, r1) ← untilCmd (rest.length + 1) w!"rVert" 0 [] rest
          let k ← restrictBar inner
          let (x, r2) ← run f (.additive false) (inner.take k)
          if !r2.isEmpty then none
          let (a, r3) ← run f .group (inner.drop (k + 2))
          if !r3.isEmpty then none
          some (.app (.id w!"@norm") [.app (.id w!"@restrict") [x, a]], r1)) <|>
        (do
          -- `\lVert x\rVert`: a norm (its space in the subscript after it)
          let (x, r1) ← run f (.additive false) rest
          let r2 ← expect (.cmd w!"rVert") r1
          some (.app (.id w!"@norm") [x], r2))
      else if n == w!"langle" then do
        -- `\langle f,g\rangle`: an inner product
        let (inner, r1) ← untilCmd (rest.length + 1) w!"rangle" 0 [] rest
        let (m, r2) ← run f (.list 0 []) (inner ++ [.rb])
        if !r2.isEmpty then none
        match m with
        | .conj [a, b] => some (.app (.id w!"@inner") [a, b], r1)
        | _ => none
      else if n == w!"otimes" then do
        -- `T^{\otimes m}`: the superscript of a tensor power
        let (a, r1) ← run f (.atom false) rest
        some (.app (.id w!"@otimes") [a], r1)
      else if n == w!"Vert" then do
        -- `\|x\|`: a norm, as `\lVert x\rVert`
        let (inner, r1) ← untilVert (rest.length + 1) 0 [] rest
        let (x, r2) ← run f (.additive false) inner
        if !r2.isEmpty then none
        some (.app (.id w!"@norm") [x], r1)
      else if n == w!"limsup" || n == w!"liminf" then
        match rest with
        | .sym 95 :: .lb :: .id v :: .cmd a :: r => do
          -- `\limsup_{t\uparrow1} e`: from below (`\uparrow`), above (`\downarrow`) or both (`\to`)
          let dir ← if a == w!"uparrow" then some w!"-" else if a == w!"downarrow" then some w!"+"
            else if a == w!"to" then some w!"" else none
          let (target, r1) ← run f (.additive false) r
          let r2 ← expect .rb r1
          let (body, r3) ← run f (.product false) r2
          some (.app (.id (w!"@" ++ n ++ dir)) [.id v, target, body], r3)
        | _ => none
      else if n == [35] then do
        -- `\#\{…\}`, `\#A`: the number of elements of a set
        let (x, r1) ← run f (.atom false) rest
        some (.app (.id w!"@card") [x], r1)
      else if n == w!"@ind" then
        -- `\mathbf 1\{φ\}`, `\mathbf 1_{\{φ\}}`: the indicator of a condition (of several:
        -- of all of them); `\mathbf 1_A(x)`: of the set `A`, at `x`
        let ofConds (m : MT) (r : List MTok) : R := match m with
          | .conj [c] => some (.app (.id w!"@ind") [c], r)
          | .conj (c :: cs) => some (.app (.id w!"@ind") [.conj (c :: cs)], r)
          | _ => none
        match rest with
        | .setl :: r => do
          let (m, r1) ← run f (.list 125 []) r
          ofConds m r1
        | .sym 95 :: .lb :: .setl :: r => do
          let (m, r1) ← run f (.list 125 []) r
          let r2 ← expect .rb r1
          ofConds m r2
        | .sym 95 :: r => do
          -- the set, then the point: the condition `x\in A`, as it is read elsewhere
          let (set, r1) ← match r with
            | .lb :: body => untilClose (body.length + 1) 0 [] body
            | t :: after => some ([t], after)
            | [] => none
          let r2 ← expect (.sym 40) r1
          let (x, r3) ← run f (.additive false) r2
          let r4 ← expect (.sym 41) r3
          let (m, r5) ← run f .top ([MTok.id w!"@pt", .cmd w!"in"] ++ set)
          if !r5.isEmpty then none
          some (.app (.id w!"@ind") [MT.substId w!"@pt" x 64 m], r4)
        | _ => none
      else if n == w!"lfloor" || n == w!"lceil" then do
        -- `\lfloor x\rfloor`, `\lceil x\rceil`
        let (x, r1) ← run f (.additive false) rest
        let r2 ← expect (.cmd (if n == w!"lfloor" then w!"rfloor" else w!"rceil")) r1
        some (.app (.id (if n == w!"lfloor" then w!"@floor" else w!"@ceil")) [x], r2)
      else if n == w!"min" || n == w!"max" then
        match rest with
        | .sym 40 :: r => do
          -- `\max(a,b)`
          let (m, r') ← run f (.list 41 []) r
          match m with
          | .conj xs => if xs.length < 2 then none else some (if n == w!"min" then .minm xs else .maxm xs, r')
          | _ => none
        | .setl :: r =>
          (do
            let (m, r') ← run f (.list 125 []) r
            match m with
            | .conj xs => some (if n == w!"min" then .minm xs else .maxm xs, r')
            | _ => none) <|>
          (do
            let (st, r') ← setBuilder f r
            some (.extr (n == w!"max") st, r'))
        | .sym 95 :: r => do
          -- `\max_{x\in A} e`, `\max_{1\le a<b} e`, `\min_{\substack{…}} e`
          let (parts, r1) ← subParts r
          let conds ← parts.mapM fun p => do
            let (m, rest) ← run f .top p
            if rest.isEmpty then some m else none
          let (body, r2) ← run f (.product false) r1
          if let some im := extrImage conds body then some (.extr (n == w!"max") im, r2) else
          let (v, dom) ← extrRange conds
          some (.extr (n == w!"max") (.image body v dom), r2)
        | _ => none
      else if n == w!"int" then
        match rest with
        | .sym 95 :: r => do
          let (lo, r1) ← run f .group r
          match r1 with
          | .sym 94 :: r2 => do
            let (hi, r3) ← run f .group r2
            integralBody f lo hi r3
          -- `\int_{\mathbb{R}^3} e\,dx`: over a domain (`hi` is the marker `@over`)
          | _ => integralBody f lo (.id w!"@over") r1
        -- `\int e\,\mathrm{d}C(u,v)`: against a distribution function, over its whole domain
        -- (the marker `@whole`)
        | _ => do
          let (m, r1) ← integralBody f (.id w!"@whole") (.id w!"@over") rest
          match m with
          | .app (.id n) _ => if n == w!"@intd" then some (m, r1) else none
          | _ => none
      else if (relOf (.cmd n)).isSome || n == w!"not" || (negRel n).isSome || n == w!"mapsto" || n == w!"to" || n == w!"qquad" || n == w!"quad" ||
          n == w!"approx" || n == w!"ldots" || wConnectives.contains n || n == w!"rfloor" ||
          n == w!"rceil" then none
      else some (.id ([92] ++ n), rest)
    | .begin e :: rest =>
      if e == w!"cases" then run f (.casesRows []) rest else none
    | _ => none
  | f + 1, .number acc, ts =>
    match ts with
    | .digit d :: rest => run f (.number (10 * acc + d)) rest
    | _ => some (.num acc, ts)
  | f + 1, .group, ts =>
    match ts with
    -- `x^{*}`, `C_{1}^{*}`, `R^{+}`: a braced star or sign, as without the braces
    | .lb :: .sym 42 :: .rb :: rest => some (.id [42], rest)
    | .lb :: .sym 45 :: .rb :: rest => some (.id [45], rest)
    | .lb :: .sym 43 :: .rb :: rest => some (.id [43], rest)
    | .lb :: rest =>
      (do
        let (x, r1) ← run f .top rest
        let r2 ← expect .rb r1
        some (x, r2)) <|>
      (do
        -- a list index `\Omega_{\rho,\gamma}`
        let (m, r1) ← run f (.list 0 []) rest
        match m with
        | .conj xs => some (.tuple xs, r1)
        | _ => none)
    | .digit d :: rest => some (.num d, rest)
    | .id n :: rest => some (ownTerm n, rest)
    | .cmd n :: rest => some (.id ([92] ++ n), rest)
    -- `g_*`, `R^-`, `R^+`
    | .sym 42 :: rest => some (.id [42], rest)
    | .sym 45 :: rest => some (.id [45], rest)
    | .sym 43 :: rest => some (.id [43], rest)
    | _ => none
  | _ + 1, .args acc, ts => some (.tuple acc.reverse, ts)
  | f + 1, .list close acc, ts =>
    match (if close == 125 then quantHead ts else none) with
    -- a condition of a set that begins with a quantifier, `\{v\in V : \exists e\in F,\ v\in e\}`: as in a formula (`logic`), its
    -- domain ends at the first `:` or `,` (or the next quantifier), and the conditions after it are its body; after `\forall` one
    -- condition, since a second one could also stand outside of it
    | some (isAll, vs, r) => do
      let (dom, r1) ← run f (.additive false) r
      let r2 ← match r1 with
        | .sym 44 :: r' | .sym 58 :: r' => some r'
        | t :: _ => if t == .cmd w!"exists" || t == .cmd w!"forall" then some r1 else none
        | [] => none
      let (body, r3) ← run f (.list 125 []) r2
      match body with
      | .conj cs => if isAll && cs.length > 1 then none else some (MT.conj ((MT.quant isAll vs dom (condBody cs)) :: acc).reverse, r3)
      | _ => none
    | none => do
      let (x, r1) ← run f .top ts
      match (if close == 125 then quantAfter r1 else none) with
      -- the quantifier after the conditions: `for some` is about all of them, `for all` about the one that it follows, which is
      -- then the only one
      | some (isAll, vs, r) => do
        let (dom, r2) ← run f (.additive false) r
        if isAll && !acc.isEmpty then none else
        match r2 with
        | .setr :: r3 => some (MT.conj [MT.quant isAll vs dom (condBody (x :: acc).reverse)], r3)
        | _ => none
      | none =>
      match r1 with
      | .sym 44 :: r2 => run f (.list close (x :: acc)) r2
      | t :: r2 =>
        if (close == 41 && t == .sym 41) || (close == 125 && t == .setr) || (close == 0 && t == .rb) then
          some (MT.conj (x :: acc).reverse, r2)
        else none
      | [] => none
  | f + 1, .casesRows acc, ts =>
    match ts with
    | .finish e :: rest => if e == w!"cases" then some (.cases acc.reverse, rest) else none
    | _ => do
      let (v, r1) ← run f (.additive false) ts
      let r1 := match r1 with | .sym 44 :: r => r | r => r
      let r2 ← expect (.sym 38) r1
      -- `v & \text{if } φ`, and a last row `v & \text{otherwise}`
      let r2 := match r2 with
        | .text w :: r => if w == w!"if" || w == w!"for" || w == w!"when" then r else r2
        | r => r
      let (c, r3) ← match r2 with
        | .text w :: r => if w == w!"otherwise" || w == w!"else" then some (MT.text w, r) else none
        | _ => run f .top r2
      let r4 := match r3 with | .sym 44 :: r => r | .sym 46 :: r => r | r => r
      match r4 with
      | .row :: r5 => run f (.casesRows ((v, c) :: acc)) r5
      | _ => run f (.casesRows ((v, c) :: acc)) r4
where
  chainRest : Nat → MT → List (Rel × MT) → List MTok → R
    | 0, _, _, _ => none
    | g + 1, x, acc, ts =>
      match ts with
      | t :: rest =>
        -- `x\not\sim y`, `x\nsim y`, `x\not\le y`: the relation does not hold (alone, not in a
        -- chain of relations)
        let negated : Option (MTok × List MTok) := match t, rest with
          | .cmd n, r :: rest' =>
            if n == w!"not" then (if (relOf r).isSome then some (r, rest') else none)
            else (negRel n).map (·, rest)
          | _, _ => none
        if let some (rt, rest1) := negated then
          if !acc.isEmpty then none else do
          let r ← relOf rt
          let (y, rest') ← run g (.additive false) rest1
          if (rest'.head?.bind relOf).isSome then none
          let e : MT := match r with
            | .eq => chainOf x [(.ne, y)]
            | .mem => chainOf x [(.nmem, y)]
            | .dvd => chainOf x [(.ndvd, y)]
            | _ => .lnot (chainOf x [(r, y)])
          some (e, rest')
        else
        match relOf t with
        | some r => do
          let (y, rest') ← run g (.additive false) rest
          -- `a\equiv b\pmod m`: the modulus belongs to the congruence
          match rest' with
          | .cmd pm :: r2 =>
            if pm == w!"pmod" then do
              let (m, r3) ← run g .group r2
              chainRest g x ((r, .app (.id w!"@mod") [y, m]) :: acc) r3
            else chainRest g x ((r, y) :: acc) rest'
          | _ => chainRest g x ((r, y) :: acc) rest'
        | none =>
          -- `\approx 0.4002`: a numerical illustration, which asserts nothing
          if t == .cmd w!"approx" then
            let rest' := rest.dropWhile fun u => match u with
              | .digit _ | .sym 46 | .cmd [108, 100, 111, 116, 115] | .cmd [100, 111, 116, 115] => true
              | _ => false
            some (chainOf x acc.reverse, rest')
          else some (chainOf x acc.reverse, ts)
      | [] => some (chainOf x acc.reverse, ts)
  addRest : Nat → Bool → MT → List MTok → R
    | 0, _, _, _ => none
    | g + 1, bar, x, ts =>
      match ts with
      | .sym 43 :: rest => do
        let (y, rest') ← run g (.product bar) rest
        let y := markOp y (rest.take (rest.length - rest'.length)) true
        addRest g bar (markBefore [.cmd w!"sqcup"] rest' (.add x y)) rest'
      | .sym 45 :: rest => do
        let (y, rest') ← run g (.product bar) rest
        let y := markOp y (rest.take (rest.length - rest'.length)) true
        addRest g bar (markBefore [.cmd w!"sqcup"] rest' (.minus x y)) rest'
      -- `A\cup B`
      | .cmd [99, 117, 112] :: rest => do
        let (y, rest') ← run g (.product bar) rest
        let y := markOp y (rest.take (rest.length - rest'.length))
        addRest g bar (.app (.id w!"\\cup") [x, y]) rest'
      -- `U\oplus W`
      | .cmd [111, 112, 108, 117, 115] :: rest => do
        let (y, rest') ← run g (.product bar) rest
        let y := markOp y (rest.take (rest.length - rest'.length))
        addRest g bar (.app (.id w!"\\oplus") [x, y]) rest'
      -- `a\sqcup b`: the join of two elements of a lattice
      | .cmd [115, 113, 99, 117, 112] :: rest => do
        let (y, rest') ← run g (.product bar) rest
        let y := markOp y (rest.take (rest.length - rest'.length))
        addRest g bar (markBefore [.sym 43, .sym 45] rest' (.app (.id w!"\\sqcup") [x, y])) rest'
      -- `A\setminus B`
      | .cmd [115, 101, 116, 109, 105, 110, 117, 115] :: rest => do
        let (y, rest') ← run g (.product bar) rest
        let y := markOp y (rest.take (rest.length - rest'.length))
        addRest g bar (.app (.id w!"\\setminus") [x, y]) rest'
      | _ => some (x, ts)
  opRest : Nat → Bool → MT → List MTok → R
    | 0, _, _, _ => none
    | g + 1, bar, x, ts =>
      match ts with
      | .cmd n :: rest =>
        -- (`a\sqcap b`: the meet of two elements of a lattice, whose operands are products too)
        let meet : Bool := n == w!"sqcap"
        if !meet && !opSyms.contains n then some (x, ts) else do
        let (y0, r1) ← run g (.factor bar) rest
        let (y, r2) ← mulRest g bar y0 r1
        let y := if !meet && openOperand false y (rest.take (rest.length - r2.length)) then MT.app (.id w!"@opchain") [y] else y
        let node := MT.app (.id ([92] ++ n)) [x, y]
        -- (another operation symbol after it: two in a row)
        match r2 with
        | .cmd m :: _ =>
          if meet && m == w!"sqcap" then opRest g bar node r2
          else if m == w!"sqcap" || opSyms.contains m then opRest g bar (.app (.id w!"@opchain") [node]) r2
          else some (node, r2)
        | _ => some (node, r2)
      | _ => some (x, ts)
  mulRest : Nat → Bool → MT → List MTok → R
    | 0, _, _, _ => none
    | g + 1, bar, x, ts =>
      match ts with
      | .sym 42 :: rest | .cmd [99, 100, 111, 116] :: rest => do
        let (y, rest') ← run g (.factor bar) rest
        mulRest g bar (.mul x y) rest'
      | .sym 47 :: rest => do
        let (y, rest') ← run g (.factor bar) rest
        -- (`x/2y`, `x^2/2\sigma^2`: is the next factor below the slash? marked, and not read. A
        -- denominator in parentheses, `x/(2y)z`, shows where it ends)
        let more := rest.head? != some (.sym 40) && !ownFactor rest' &&
          (match rest' with | t :: _ => startsFactor t | [] => false) && (run g (.atom bar) rest').isSome
        mulRest g bar (if more then .app (.id w!"@slashmul") [.div x y] else .div x y) rest'
      -- `A\times B`
      | .cmd [116, 105, 109, 101, 115] :: rest => do
        let (y, rest') ← run g (.factor bar) rest
        mulRest g bar (.app (.id w!"\\times") [x, y]) rest'
      -- `M\otimes_R N`, `m\otimes n`: a tensor product of two modules over the ring in the
      -- subscript (the third argument, where it is written), or a pure tensor
      | .cmd [111, 116, 105, 109, 101, 115] :: rest =>
        match rest with
        | .sym 95 :: r0 => do
          let (s, r1) ← run g (.atom false) r0
          let (y, rest') ← run g (.factor bar) r1
          mulRest g bar (.app (.id w!"\\otimes") [x, y, s]) rest'
        | _ => do
          let (y, rest') ← run g (.factor bar) rest
          mulRest g bar (.app (.id w!"\\otimes") [x, y]) rest'
      -- `A\cap B`
      | .cmd [99, 97, 112] :: rest => do
        let (y, rest') ← run g (.factor bar) rest
        mulRest g bar (.app (.id w!"\\cap") [x, y]) rest'
      -- `f\circ g`
      | .cmd [99, 105, 114, 99] :: rest => do
        let (y, rest') ← run g (.factor bar) rest
        mulRest g bar (.app (.id w!"\\circ") [x, y]) rest'
      | t :: _ =>
        -- (`[M:L][L:K]`: an index or degree after another is a factor)
        let bracketIndex : Bool := match ts with
          | .sym 91 :: .id _ :: .sym 58 :: .id _ :: .sym 93 :: _ => true
          | _ => false
        if startsFactor t || (t == .sym 124 && !bar) || bracketIndex then
          match run g (.atom bar) ts with
          | some (y0, rest') => do
            let (y, rest'') ← run g (.postfix bar y0) rest'
            mulRest g bar (.mul x y) rest''
          | none => some (x, ts)
        else some (x, ts)
      | [] => some (x, ts)
  integralBody : Nat → MT → MT → List MTok → R
    | 0, _, _, _ => none
    | g + 1, lo, hi, ts => do
      let (body, r1) ← run g (.product false) ts
      -- `\int_{[0,1]^2} e\,\mathrm{d}C(u,v)`: against the measure of the distribution
      -- function `C`, the variables of the integrand being those after it
      let against : Option (MT × List MTok) := match hi, r1 with
        | .id over, .diff :: r2 =>
          if over != w!"@over" then none else
          match run g (.factor false) r2 with
          | some (.app c args, r3) =>
            let vars := args.filterMap fun a => match a with | .id v => some v | _ => none
            if vars.length == args.length && vars.length ≥ 2 then
              some (.app (.id w!"@intd") [lo, c, .mapsto (.tuple args) body], r3)
            else none
          | _ => none
        | _, _ => none
      if let some r := against then some r else
      match r1 with
      | .diff :: .id v :: r2 => some (.int lo hi body v, r2)
      | _ =>
        -- `\int_0^1 x\,dx`: a plain `d` before the variable at the end
        match plainDiff 8 body with
        | some (b, v) => some (.int lo hi b v, r1)
        | none => none
  setBuilder : Nat → List MTok → R
    | 0, _ => none
    | g + 1, ts => (do
      -- `{1\le n\le N : conds}`: a variable bounded by inequalities, an index among the
      -- integers, any other among the real numbers
      let (c, r1) ← run g .top ts
      let r2 ← expect (.sym 58) r1
      let ineq (r : Rel) : Bool := r == .lt || r == .le || r == .gt || r == .ge
      let v ← match c with
        | .chain _ [(r1, .id v), (r2, _)] => if ineq r1 && ineq r2 then some v else none
        | .chain (.id v) [(r, _)] => if ineq r then some v else none
        | _ => none
      let (conds, r3) ← run g (.list 125 []) r2
      match conds with
      | .conj cs =>
        some (.setOf (.id v) (if isIndexName v then .id w!"\\mathbb{Z}" else unstatedReals) (c :: cs), r3)
      | _ => none) <|> do
      -- `{pat ∈ dom : conds}` or `{elem : v ∈ dom}`
      let (head, r1) ← run g (.additive false) ts
      match r1 with
      | .cmd n :: r2 =>
        if n == w!"in" then do
          let (dom, r3) ← run g (.additive false) r2
          let r4 ← expect (.sym 58) r3
          let (conds, r5) ← run g (.list 125 []) r4
          match conds with
          | .conj cs => some (.setOf head dom cs, r5)
          | _ => none
        else none
      | .sym 58 :: r2 =>
        (do
          let (v, r3) ← (match r2 with | .id v :: r => some (v, r) | _ => none : Option (Codes × List MTok))
          let r4 ← expect (.cmd w!"in") r3
          let (dom, r5) ← run g (.additive false) r4
          let r6 ← expect .setr r5
          some (.image head v dom, r6)) <|>
        (do
          let (conds, r3) ← run g (.list 125 []) r2
          match conds with
          | .conj cs => some (.setCond head cs, r3)
          | _ => none)
      | _ => none

/-- Displays: aligned rows and formula lists separated by `,\qquad`.
A row beginning with a relation continues the previous row's chain. -/
def splitTop : Nat → List MTok → List MTok → Nat → List (List MTok) → List (List MTok)
  | 0, cur, _, _, acc => (cur.reverse :: acc).reverse
  | _ + 1, cur, [], _, acc => (cur.reverse :: acc).reverse
  | f + 1, cur, t :: ts, depth, acc =>
    let depth' := match t with
      | .lb | .setl | .sym 40 | .sym 91 | .begin _ => depth + 1
      | .rb | .setr | .sym 41 | .sym 93 | .finish _ => depth - 1
      | _ => depth
    -- (`,\quad` separates formulas too; a `\quad` without a comma is only space)
    if depth == 0 && (t == .row || t == .cmd w!"qquad" ||
        (t == .cmd w!"quad" && (match cur with | .sym 44 :: _ => true | _ => false))) then
      let cur' := match cur with | .sym 44 :: c => c | c => c
      if cur'.isEmpty then splitTop f [] ts depth' acc
      else splitTop f [] ts depth' (cur'.reverse :: acc)
    else if depth == 0 && t == .sym 38 then
      -- `a, & b`: a column of equations; otherwise an alignment point
      match cur with
      | .sym 44 :: c => if c.isEmpty then splitTop f [] ts depth' acc else splitTop f [] ts depth' (c.reverse :: acc)
      | _ => splitTop f cur ts depth' acc
    else if depth == 0 && (match t with | .text _ => true | _ => false) then
      let cur' := match cur with | .sym 44 :: c => c | c => c
      let acc := if cur'.isEmpty then acc else cur'.reverse :: acc
      splitTop f [] ts depth' ([t] :: acc)
    else splitTop f (t :: cur) ts depth' acc

def stripEnv : List MTok → List MTok
  | .begin e :: ts =>
    if e == w!"aligned" || e == w!"gathered" || e == w!"split" then
      match ts.reverse with
      | .finish e' :: r => if e' == e then r.reverse else .begin e :: ts
      | _ => .begin e :: ts
    else .begin e :: ts
  | ts => ts

/-- Split at the first token with `isOp` outside brackets and braces. -/
def splitTop1 (isOp : MTok → Bool) : Nat → Int → List MTok → List MTok → Option (List MTok × List MTok)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | f + 1, d, acc, t :: ts =>
    if d == 0 && isOp t then some (acc.reverse, ts) else
    match t with
    | .lb | .setl | .sym 40 | .sym 91 | .begin _ => splitTop1 isOp f (d + 1) (t :: acc) ts
    | .rb | .setr | .sym 41 | .sym 93 | .finish _ => splitTop1 isOp f (d - 1) (t :: acc) ts
    | _ => splitTop1 isOp f d (t :: acc) ts

def isCmdIn (ops : List Codes) : MTok → Bool
  | .cmd n => ops.contains n
  | _ => false

/-- The parts between top-level commas (`C_{j,I},b_{j,I}`). -/
def commaParts : Nat → Int → List MTok → List MTok → List (List MTok) → List (List MTok)
  | 0, _, cur, _, acc => (cur.reverse :: acc).reverse
  | _ + 1, _, cur, [], acc => (cur.reverse :: acc).reverse
  | f + 1, d, cur, t :: ts, acc =>
    if d == 0 && t == .sym 44 then commaParts f d [] ts (cur.reverse :: acc) else
    let d' := match t with
      | .lb | .setl | .sym 40 | .sym 91 | .begin _ => d + 1
      | .rb | .setr | .sym 41 | .sym 93 | .finish _ => d - 1
      | _ => d
    commaParts f d' (t :: cur) ts acc

/-- The name of a quantified variable, with its subscript (`C`, `C_m`, `C_{j,I}`; as
`Elab.symKey` names it). -/
def quantVarKey : List MTok → Option Codes
  | [.id k] => some k
  | [.id k, .sym 95, .id i] => some (k ++ [95] ++ i)
  | .id k :: .sym 95 :: .digit d :: ds => do
    let ns ← ds.mapM fun t => match t with | .digit e => some e | _ => none
    some (k ++ [95] ++ (d :: ns).flatMap fun e => (Nat.toDigits 10 e).map Char.toNat)
  | .id k :: .sym 95 :: .lb :: rest => do
    let inner ← match rest.reverse with | .rb :: r => some r.reverse | _ => none
    match inner with
    | [.id i] => some (k ++ [95] ++ i)
    | _ =>
      let parts := (commaParts (inner.length + 1) 0 [] inner []).filter (!·.isEmpty)
      let ns ← parts.mapM fun p => match p with | [.id n] => some n | _ => none
      if ns.length < 2 then none
      some (k ++ [95, 123] ++ (ns.intersperse [44]).flatten ++ [125])
  | _ => none

/-! ### Braces around one term

`\{a+1\}` is the set with this element, and in some articles the fractional part of a number. Braces are parentheses where the formula needs
parentheses: around a sum that is a factor, that is subtracted or to which an operator applies (`n\{1-x\}`, `\int_0^1\{f(x)+g(x)\}\de x`), around the
base of a power (`\{f(x)\}^2`), after a slash, and around the argument of a named function (`\exp\{-x^2\}`). -/

/-- The tokens of a group outside of its inner brackets. -/
def topToks (ts : List MTok) : List MTok := ((ts.zip (depths ts)).filter (·.2 == 0)).map (·.1)

/-- Whether the tokens in braces are one term: no list, no condition, no dots. -/
def oneTerm (inner : List MTok) : Bool :=
  let top := topToks inner
  let apart (t : MTok) : Bool := match t with
    | .sym c => c == 44 || c == 58 || c == 59
    | .row | .text _ | .begin _ => true
    | .cmd n => wConnectives.contains n || [w!"mid", w!"colon", w!"not", w!"quad", w!"qquad", w!"to", w!"mapsto"].contains n
    | t => isDots t
  !inner.isEmpty && !top.any (fun t => apart t || (relOf t).isSome) && (top.filter (· == .sym 124)).length % 2 == 0

/-- Whether the tokens are subscripts, exponents and primes, `_{n+1}^2`. -/
def onlyScripts : Nat → List MTok → Bool
  | _, [] => true
  | 0, _ => false
  | f + 1, t :: r =>
    if t == .sym 39 then onlyScripts f r else
    if t != .sym 94 && t != .sym 95 then false else
    match r with
    | .lb :: r' => match untilClose (r'.length + 1) 0 [] r' with
      | some (_, r'') => onlyScripts f r''
      | none => false
    | _ :: r' => onlyScripts f r'
    | [] => false

/-- Whether the term `inner` in braces, after the token `before` and before the tokens `rest`, needs parentheses there. -/
def needsParens (before : Option MTok) (inner rest : List MTok) : Bool :=
  let top := topToks inner
  let sum := top.any fun t => t == .sym 43 || t == .sym 45 || t == .cmd w!"pm" || t == .cmd w!"mp"
  let symbol := inner.all isDigitTok || (match inner with | .id _ :: r => onlyScripts (r.length + 1) r | _ => false)
  let operators : List Codes := [w!"sum", w!"prod", w!"int", w!"iint", w!"iiint", w!"oint", w!"lim"]
  let ends (t : MTok) : Bool := match t with
    | .id _ | .digit _ | .rb | .setr => true
    | .sym c => c == 41 || c == 93 || c == 39 || c == 33 || c == 45 || c == 47 || c == 42
    | .cmd n => n == w!"cdot" || operators.contains n
    | _ => false
  let begins (t : MTok) : Bool := startsFactor t || t == .diff || t == .sym 47 || t == .sym 42 || t == .sym 33 || t == .sym 39 || t == .cmd w!"cdot"
  let next := rest.head?
  let function : Bool := match before with
    | some (.cmd n) => wFunctions.contains n && !measures.contains n
    | some (.id n) => !symbol && (n.take 13 == w!"\\operatorname" || n == w!"\\mathbb{E}" || n == w!"\\mathbf{E}" || n == w!"\\mathrm{E}")
    | _ => false
  function || (sum && (before.any ends || next.any begins)) || (!symbol && (next == some (.sym 94) || before == some (.sym 47))) ||
    (top.any (isCmdIn operators) && next.any begins)

/-- The tokens of a formula with parentheses for the braces that are parentheses. -/
def braceToks : Nat → Option MTok → List MTok → List MTok
  | 0, _, ts => ts
  | _ + 1, _, [] => []
  | f + 1, before, t :: ts =>
    if t != .setl then t :: braceToks f (some t) ts else
    match untilSetr (ts.length + 1) 0 [] ts with
    | none => t :: braceToks f (some t) ts
    | some (inner, rest) =>
      let body := braceToks f none inner
      if oneTerm inner && needsParens before inner rest then .sym 40 :: (body ++ .sym 41 :: braceToks f (some (.sym 41)) rest)
      else .setl :: (body ++ .setr :: braceToks f (some .setr) rest)

/-- Whether braces of a formula are parentheses. -/
def bracesAsParens (ts : List MTok) : Bool := ts.contains .setl && braceToks (ts.length + 1) none ts != ts

/-- The terms of a formula in braces that can be a set with one element or a fractional part: braces around one term which are no parentheses, and which
are not beside a set operation (`x\in\{a\}`, `A\cup\{a\}`). -/
def looseBraces (ts : List MTok) : List (List MTok) :=
  let ts := braceToks (ts.length + 1) none ts
  let ofSets (more : List Codes) (t : MTok) : Bool := match t with
    | .cmd n => more.contains n || [w!"cup", w!"cap", w!"setminus", w!"subset", w!"subseteq", w!"subsetneq", w!"supset", w!"supseteq", w!"supsetneq",
        w!"times", w!"sqcup", w!"uplus", w!"triangle", w!"bigtriangleup"].contains n
    | _ => false
  (List.range ts.length).filterMap fun k => match ts.drop k with
    | .setl :: r => (match untilSetr (r.length + 1) 0 [] r with
      | some (inner, rest) => if oneTerm inner && !(k > 0 && (ts[k - 1]?).any (ofSets [w!"in", w!"notin"])) && !rest.head?.any (ofSets [w!"ni"]) then some inner else none
      | none => none)
    | _ => none

/-- `run` for all tokens of a formula. -/
def runAll (m : Mode) (ts : List MTok) : R :=
  run (8 * ts.length + 64) m (if ts.contains .setl then braceToks (ts.length + 1) none ts else ts)

/-- The whole token list as one chain (or term). -/
def wholeTop (ts : List MTok) : Option MT :=
  match runAll .top ts with
  | some (x, []) => some x
  | _ => none

/-- The tokens inside the parentheses or braces that enclose all of `ts`: `(φ\land ψ)`. -/
def enclosed (ts : List MTok) : Option (List MTok) :=
  let opens (t : MTok) : Bool := t == .sym 40 || t == .lb
  let closes (t : MTok) : Bool := t == .sym 41 || t == .rb
  let rec go : Nat → List MTok → List MTok → Option (List MTok)
    | _, [], _ => none
    | d, [c], acc => if closes c && d == 0 then some acc.reverse else none
    | d, t :: r, acc =>
      if opens t then go (d + 1) r (t :: acc)
      else if closes t then (if d == 0 then none else go (d - 1) r (t :: acc))
      else go d r (t :: acc)
  match ts with
  | o :: rest => if opens o then go 0 rest [] else none
  | [] => none

/-- The formula without braces around the whole of it, which are not printed. -/
def unbraced : Nat → List MTok → List MTok
  | 0, ts => ts
  | f + 1, ts => match ts with
    | .lb :: _ => match enclosed ts with
      | some inner => unbraced f inner
      | none => ts
    | _ => ts

/-- `x\iff y` (`iff`) or `x\implies y`, read from the tokens `a` and `b`. If the second part has the same sign outside parentheses, the formula is a chain,
`A\iff B\iff C`, which states every two neighbours, and this part is marked (`@more`, `Elab.chainLinks`). A part with the other sign is marked too
(`@mixedsigns`): `A\implies B\iff C` does not say what the signs join. -/
def linked (iff : Bool) (a b : List MTok) (x y : MT) : MT :=
  let shown (m : MT) (ts : List MTok) : Bool :=
    let has (signs : List Codes) : Bool := (splitTop1 (isCmdIn signs) (ts.length + 1) 0 [] (unbraced 8 ts)).isSome
    match m with
    | .liff _ _ => has wIff
    | .limp _ _ => has wImp
    | _ => false
  let same : Bool := match y with
    | .liff _ _ => iff
    | .limp _ _ => !iff
    | _ => false
  let x := if shown x a then MT.app (.id w!"@mixedsigns") [x] else x
  let y := if shown y b then MT.app (.id (if same then w!"@more" else w!"@mixedsigns")) [y] else y
  if iff then .liff x y else .limp x y

/-- Whether an operator such as `\sum_k`, `\lim_{n\to\infty}` or `\sup_{x\in A}` in these tokens applies to all that follows it, so that nothing says whether a sign behind them
belongs to its argument. Not `\max\{x,y\}` and `(\sum_kx_k)`. -/
def largeOpen (ts : List MTok) : Bool :=
  ((ts.zip (ts.drop 1)).zip (depths ts)).any fun ((t, u), d) => d == 0 && match t with
    | .cmd n => [w!"sum", w!"prod", w!"lim", w!"limsup", w!"liminf"].contains n || ([w!"max", w!"min", w!"sup", w!"inf"].contains n && u == .sym 95)
    | _ => false

/-- The marks of `besideSums`. -/
def besideMarks : List Codes := [w!"@besidesum", w!"@besidelarge"]

/-- The parts `x` and `y` of `x\wedge y` or `x\vee y`, read from the tokens `a` and `b`. Where one of them is no statement, the sign may be the
operation on numbers, the smaller or the larger of two: a part whose term beside the sign is a sum without parentheses is marked then
(`@besidesum`), since `x\wedge y+z` does not say which is applied first, and so is `\sum_kx_k` in `\sum_kx_k\wedge y` (`@besidelarge`). -/
def besideSums (a b : List MTok) (x y : MT) : MT × MT :=
  let rec stated : Nat → MT → Bool
    | 0, _ => false
    | f + 1, m => match m with
      | .chain _ (_ :: _) | .quant .. | .lnot _ | .liff _ _ | .limp _ _ => true
      | .land p q | .lor p q => stated f p && stated f q
      | _ => false
  if stated 16 x && stated 16 y then (x, y) else
  let mark (left : Bool) (m : MT) (ts : List MTok) : MT :=
    let ds := depths ts
    let rels := ((ts.zip ds).zipIdx.filter fun ((t, d), _) => d == 0 && ((relOf t).isSome || t == .cmd w!"not" ||
      (match t with | .cmd n => (negRel n).isSome | _ => false))).map (·.2)
    let (t, u) : MT × List MTok := match m with
      | .chain h rs =>
        if left then ((rs.getLast?.map (·.2)).getD h, ts.drop ((rels.getLast?.map (· + 1)).getD 0))
        else (h, ts.take (rels.head?.getD ts.length))
      | m => (m, ts)
    let sum : Bool := match t with
      | .add _ _ | .minus _ _ => true
      | .neg _ => left
      | _ => false
    -- (a group in brackets `[…]`)
    let square : Bool := u.head? == some (.sym 91) && ((u.zip (depths u)).drop 1).dropLast.all (·.2 ≥ 1)
    if left && largeOpen u then .app (.id w!"@besidelarge") [m] else
    if sum && !parenClosed u && !square then .app (.id w!"@besidesum") [m] else m
  (mark true x a, mark false y b)

/-- A quantifier of a formula that gives its letters no domain, `\forall n\colon a_n>0`. As after the words `for all $n$`, the terms that have
a letter in a subscript or as an argument say what it ranges over (`withUses`); an index letter that no term has is a finding (`aloneIssue`), and
another letter is a real number. -/
def bareQuant (isAll : Bool) (body : MT) : List Codes → MT
  | [] => body
  | v :: vs =>
    let says (w : Codes) : Bool := isIndexLetter w || !(MT.valueTerms w 64 body).isEmpty
    let reals : MT := alone (.id w!"\\mathbb{R}")
    if !(v :: vs).any says then .quant isAll (v :: vs) reals body else
    if (v :: vs).all isIndexLetter then .quant isAll (v :: vs) (withUses (v :: vs) [body] (alone unstatedReals)) body else
    .quant isAll [v] (if says v then withUses [v] [body] (if isIndexLetter v then alone unstatedReals else reals) vs else reals) (bareQuant isAll body vs)

/-- A formula with connectives and quantifiers: `\forall x\in A: φ`, `φ\Rightarrow ψ`,
`φ\iff ψ`, `φ\lor ψ`, `φ\land ψ`, `\neg φ`; its atoms are chains. A quantifier's
domain ends at the first `:` or `,`, and its body extends to the end. -/
def logic : Nat → List MTok → Option MT
  | 0, _ => none
  | f + 1, ts =>
    let quant : Option MT := match ts with
      | .cmd q :: rest =>
        if q == w!"forall" || q == w!"exists" then do
          (do
            let (vs, r) ← quantVars rest
            -- the domain ends at `:`, `,` or the next quantifier
            let isQ (t : MTok) := t == .cmd w!"exists" || t == .cmd w!"forall"
            let (dts, bts) ← splitTop1 (fun t => t == .sym 58 || t == .sym 44 || isQ t) (r.length + 1) 0 [] r
            let bts := match r.drop dts.length with
              | t :: _ => if isQ t then t :: bts else bts
              | [] => bts
            let dom ← match runAll (.additive false) dts with
              | some (x, []) => some x
              | _ => none
            let body ← logic f bts
            some (.quant (q == w!"forall") vs dom body)) <|>
          (do
            -- `\exists C_{j,I},b_{j,I}: φ`: real numbers (the variables may have subscripts)
            let (vts, bts) ← splitTop1 (fun t => t == .sym 58) (rest.length + 1) 0 [] rest
            let parts := (commaParts (vts.length + 1) 0 [] vts []).filter (!·.isEmpty)
            let vs ← parts.mapM quantVarKey
            if vs.isEmpty then none
            let body ← logic f bts
            some (bareQuant (q == w!"forall") body vs))
        else none
      | _ => none
    match quant with
    | some m => some m
    | none =>
    let split (ops : List Codes) := splitTop1 (isCmdIn ops) (ts.length + 1) 0 [] ts
    match split wIff with
    | some (a, b) => do some (linked true a b (← logic f a) (← logic f b))
    | none =>
    match split wImp with
    | some (a, b) => do some (linked false a b (← logic f a) (← logic f b))
    | none =>
    match split wOr with
    | some (a, b) => do
      let (x, y) := besideSums a b (← logic f a) (← logic f b)
      some (.lor x y)
    | none =>
    match split wAnd with
    | some (a, b) => do
      let (x, y) := besideSums a b (← logic f a) (← logic f b)
      some (.land x y)
    | none =>
    -- (a formula in parentheses or braces with connectives inside: `(φ\land ψ)\Rightarrow χ`)
    let grouped : Option MT := (enclosed ts).bind fun inner =>
      if inner.any (isCmdIn wConnectives) then logic f inner else none
    -- (`\vee` and `\wedge` inside a term, `a\wedge(b\vee c)`, where no statement can stand: the
    -- join and the meet of two elements, as `\sqcup` and `\sqcap`)
    let asLattice : Option MT :=
      if ts.any (fun t => t == .cmd w!"vee" || t == .cmd w!"wedge") then
        wholeTop (ts.map fun t => if t == .cmd w!"vee" then .cmd w!"sqcup" else if t == .cmd w!"wedge" then .cmd w!"sqcap" else t)
      else none
    match ts with
    | .cmd n :: rest => if n == w!"neg" || n == w!"lnot" then (logic f rest).map .lnot else wholeTop ts <|> asLattice
    | _ => wholeTop ts <|> grouped <|> asLattice

/-- Spellings of number theory: `\mid` separates a set-builder (`\{n\mid n>0\}`) and is
divisibility elsewhere; a modulus `(\bmod m)`, `(\operatorname{mod} m)` or `\pmod m`
is `\pmod{m}`. `sets` has an entry for each set brace open: whether its separator is
still to come (the separator is the first `\mid` or `:` of a set). -/
def modToks : Nat → List Bool → List MTok → List MTok
  | 0, _, ts => ts
  | _ + 1, _, [] => []
  | f + 1, sets, t :: ts =>
    match t, sets with
    | .setl, _ => .setl :: modToks f (true :: sets) ts
    | .setr, _ :: r => .setr :: modToks f r ts
    | .cmd m, true :: r =>
      if m == w!"mid" then .sym 58 :: modToks f (false :: r) ts else .cmd m :: modToks f sets ts
    -- after the separator `:`, `\mid` is divisibility (`\{m : m\mid 6\}`)
    | .sym 58, true :: r => .sym 58 :: modToks f (false :: r) ts
    | .sym 40, _ =>
      -- `(\bmod m)`: the modulus up to the matching parenthesis
      match ts with
      | .cmd b :: rest | .id b :: rest =>
        if b == w!"bmod" || b == w!"mod" then
          let inner := rest.takeWhile (· != .sym 41)
          if inner.isEmpty || inner.length == rest.length then .sym 40 :: modToks f sets ts
          else .cmd w!"pmod" :: .lb :: inner ++ .rb :: modToks f sets (rest.drop (inner.length + 1))
        else .sym 40 :: modToks f sets ts
      | _ => .sym 40 :: modToks f sets ts
    | .cmd pm, _ =>
      if pm == w!"pmod" then
        match ts with
        | .lb :: _ => .cmd pm :: modToks f sets ts
        | u :: rest => .cmd pm :: .lb :: u :: .rb :: modToks f sets rest
        | [] => [.cmd pm]
      else .cmd pm :: modToks f sets ts
    | _, _ => t :: modToks f sets ts

/-- `\{x\in A\,|\,x>0\}`: a colon for the bar of a set, where it is the only bar of the braces outside their inner
brackets, and no `:` or `\mid` is there. With more bars (`\{x\,|\,|x|<1\}`) nothing says which one separates, and
the set stays as it is; so do braces behind a letter, which are its argument (`P\{A\,|\,B\}`). -/
def setBars : Nat → Option MTok → List MTok → List MTok
  | 0, _, ts => ts
  | _ + 1, _, [] => []
  | f + 1, before, t :: ts =>
    let argument : Bool := match before with
      | some (.id _) | some .rb | some (.sym 41) => true
      | _ => false
    if t != .setl || argument then t :: setBars f (some t) ts else
    match untilSetr (ts.length + 1) 0 [] ts with
    | none => t :: setBars f (some t) ts
    | some (inner, rest) =>
      let ds := inner.zip (depths inner)
      let top := (ds.filter (·.2 == 0)).map (·.1)
      let one := (top.filter (· == .sym 124)).length == 1 && !(top.any fun u => u == .sym 58 || u == .cmd w!"mid")
      let inner := if one then ds.map fun p => if p.2 == 0 && p.1 == .sym 124 then .sym 58 else p.1 else inner
      .setl :: (setBars f none inner ++ .setr :: setBars f (some .setr) rest)

/-- `setBars` for all tokens of a formula. -/
def barsOfSets (ts : List MTok) : List MTok :=
  if ts.contains .setl && ts.contains (.sym 124) then setBars (ts.length + 1) none ts else ts

/-- `\nabla\cdot` is the divergence (`\operatorname{div}`): without the `\cdot`,
`\nabla u` would be the gradient. -/
def divergenceToks : List MTok → List MTok
  | .cmd n :: .cmd c :: rest =>
    if n == w!"nabla" && c == w!"cdot" then .id w!"div" :: divergenceToks rest
    else .cmd n :: divergenceToks (.cmd c :: rest)
  | t :: rest => t :: divergenceToks rest
  | [] => []

/-! ### Ellipses

`x_1+\cdots+x_n` is the sum over the integers `i` from `1` to `n` of the term that the first
and the last term are instances of; `a_1<\cdots<a_m` says that each term is less than the
next. The terms must differ in one place only, the index (`x_1` and `x_n`; `\frac1{n_1}` and
`\frac1{n_k}`; `x_0` and `x_{N-1}`). -/

/-- `x_1+\cdots+x_n`, `x_1\cdot\cdots\cdot x_n`, `A_1\cup\dots\cup A_n` as `\sum_{i=1}^{n}(x_i)` (`\prod`, `\bigcup`): the
first such ellipsis outside brackets, then inside them (`\operatorname{Var}(X_1+\cdots+X_n)`). -/
def sumEllipsis (parse : List MTok → Option MT) (ts : List MTok) : Option (List MTok) := do
  let ds := depths ts
  let n := ts.length
  let at_ (k : Nat) : MTok := ts.getD k (.sym 0)
  let ops : List (MTok × Codes) := [(.sym 43, w!"sum"), (.cmd w!"cdot", w!"prod"), (.cmd w!"cup", w!"bigcup"), (.cmd w!"cap", w!"bigcap")]
  let isEll (k : Nat) : Bool := isDots (at_ (k + 1)) && at_ (k + 2) == at_ k && ops.any (·.1 == at_ k)
  let k ← (List.range n).find? (fun k => ds.getD k 1 == 0 && isEll k) <|> (List.range n).find? isEll
  let d0 := ds.getD k 0
  let op := at_ k
  let big ← ops.lookup op
  let boundary (t : MTok) : Bool := t != op &&
    (t == .sym 43 || t == .sym 45 || t == .sym 44 || (relOf t).isSome || t == .cmd w!"quad" ||
      t == .cmd w!"qquad" || isCmdIn wConnectives t || t == .cmd w!"cup" || t == .cmd w!"cap" || t == .cmd w!"setminus")
  let isClose (t : MTok) : Bool := match t with
    | .rb | .setr | .sym 41 | .sym 93 | .finish _ => true
    | _ => false
  -- (the group of the ellipsis: from after its opening bracket to before its closing one)
  let start := ((List.range k).filter fun j => (ds.getD j 1 == d0 && boundary (at_ j)) || ds.getD j 1 < d0).getLast?.map (· + 1) |>.getD 0
  -- (`y-x_1+\dots+x_n`: the sign is of the first term alone)
  if op == .sym 43 && start ≥ 1 && at_ (start - 1) == .sym 45 then none
  let stop := ((List.range n).find? fun j => k + 2 < j && ds.getD j 1 == d0 && (boundary (at_ j) || at_ j == op || isClose (at_ j))).getD n
  let shown := splitOuter op (k + 1) 0 [] ((ts.take k).drop start) []
  let next : Option (List MTok) := if at_ stop != op then none else
    let e := ((List.range n).find? fun j => stop < j && ds.getD j 1 == d0 && (boundary (at_ j) || at_ j == op || isClose (at_ j))).getD n
    some ((ts.take e).drop (stop + 1))
  let p ← pattern parse false (op != .cmd w!"cdot") ts shown ((ts.take stop).drop (k + 3)) next
  let from_ := start + (((shown.take (shown.length - p.count)).map (·.length + 1)).foldl (· + ·) 0)
  let body := [.cmd big, .sym 95, .lb, .id p.v, .sym 61] ++ p.lo ++ [.rb, .sym 94, .lb] ++ p.hi ++ [.rb]
  let body := if op == .sym 43 then body ++ [.sym 40] ++ p.tmpl ++ [.sym 41]
    -- (one group: what follows a product is no part of its term)
    else if op == .cmd w!"cdot" then [.lb] ++ body ++ [.sym 40] ++ p.tmpl ++ [.sym 41, .rb]
    else [.lb] ++ body ++ p.tmpl ++ [.rb]
  some (ts.take from_ ++ body ++ ts.drop stop)

/-- The first factor of a product without signs, and what follows it: a number, a letter, a group in brackets, a
fraction, with its scripts. -/
def firstFactor (ts : List MTok) : Option (List MTok × List MTok) := do
  let n := ts.length
  let ds := depths ts
  -- (the end of the group that begins at `i`)
  let close (i : Nat) : Option Nat := (List.range n).find? fun j => i < j && ds.getD (j + 1) (if j + 1 == n then 0 else 1) == ds.getD i 0
  let group (i : Nat) : Option Nat := match ts[i]? with
    | some .lb => (close i).map (· + 1)
    | some _ => some (i + 1)
    | none => none
  let base ← match ts with
    | .digit _ :: _ => some (ts.takeWhile isDigitTok).length
    | .id _ :: _ => some 1
    | .lb :: _ | .sym 40 :: _ => (close 0).map (· + 1)
    | .cmd c :: _ =>
      if c == w!"frac" || c == w!"binom" then do group (← group 1)
      else if greekNames.contains c then some 1 else none
    | _ => none
  let rec scripts : Nat → Nat → Option Nat
    | 0, i => some i
    | f + 1, i => match ts[i]? with
      | some (.sym 95) | some (.sym 94) => do scripts f (← group (i + 1))
      | some (.sym 33) => scripts f (i + 1)
      | _ => some i
  let e ← scripts n base
  some (ts.take e, ts.drop e)

/-- The factors of a product, without the signs `\cdot` between them, each with its place. -/
def factorsOf : Nat → Nat → List MTok → Option (List (Nat × List MTok))
  | 0, _, _ => none
  | _ + 1, _, [] => some []
  | f + 1, i, ts => do
    let (a, r) ← firstFactor ts
    let (r, d) := match r with | .cmd c :: r' => if c == w!"cdot" && !r'.isEmpty then (r', 1) else (r, 0) | _ => (r, 0)
    some ((i, a) :: (← factorsOf f (i + a.length + d) r))

/-- `x_1\cdots x_n`, `x_1x_2\dots x_n`, `n(n-1)\cdots(n-k+1)`, `1\cdot3\cdot5\cdots(2n-1)`: a product with dots and
without a sign beside them. -/
def factorEllipsis (parse : List MTok → Option MT) (ts : List MTok) : Option (List MTok) := do
  let ds := depths ts
  let n := ts.length
  let at_ (k : Nat) : MTok := ts.getD k (.sym 0)
  let ends (t : MTok) : Bool := isLetter t || isDigitTok t || t == .rb || t == .sym 41 || t == .sym 33 || (match t with | .id _ => true | _ => false)
  let begins (t : MTok) : Bool := isLetter t || isDigitTok t || t == .lb || t == .sym 40 || t == .cmd w!"frac" || (match t with | .id _ => true | _ => false)
  let k ← (List.range n).find? fun k => k ≥ 1 && isDots (at_ k) && ends (at_ (k - 1)) && begins (at_ (k + 1))
  let d0 := ds.getD k 0
  let start := ((List.range k).filter fun j => ds.getD j 1 < d0 || (ds.getD j 1 == d0 && !(at_ j == .cmd w!"cdot" || at_ j == .cmd w!"frac" ||
    at_ j == .cmd w!"binom" || begins (at_ j) || ends (at_ j) || at_ j == .sym 95 || at_ j == .sym 94))).getLast?.map (· + 1) |>.getD 0
  -- (`a_{i_1\dots i_k}`: indices side by side, no product)
  if start ≥ 2 && at_ (start - 1) == .lb && at_ (start - 2) == .sym 95 then none
  let before ← factorsOf (n + 1) start ((ts.take k).drop start)
  let after' := ts.drop (k + 1)
  -- (terms of `r` factors, `a_1b_1\cdots a_nb_n`, `f(x_1)\cdots f(x_n)`)
  let try_ (r : Nat) : Option (List MTok) := do
    let rec firsts : Nat → List MTok → Option (List MTok)
      | 0, _ => some []
      | m + 1, ts => do
        let (a, rest) ← firstFactor ts
        some (a ++ (← firsts m rest))
    let last ← firsts r after'
    let m := before.length / r
    if m == 0 then none
    let own := before.drop (before.length - m * r)
    let shown := (List.range m).map fun j => (((own.drop (j * r)).take r).map (·.2)).flatten
    let more := after'.drop last.length
    let p ← pattern parse false false ts shown last (firsts r (match more with | .cmd c :: m => if c == w!"cdot" then m else more | _ => more))
    -- (a number alone is the first one of `1\cdot2\cdots n`; `f(1)\cdots f(n)` is another product)
    if p.tmpl == [.lb, .id p.v, .rb] && !(shown.getLast?.any fun a => (numOf a).isSome || p.count > 1) then none
    -- (a factor before of the same kind that is not the next one)
    let (from_, _) ← own[(m - p.count) * r]?
    some (ts.take from_ ++ [.lb, .cmd w!"prod", .sym 95, .lb, .id p.v, .sym 61] ++ p.lo ++ [.rb, .sym 94, .lb] ++ p.hi ++
      [.rb, .sym 40] ++ p.tmpl ++ [.sym 41, .rb] ++ after'.drop last.length)
  try_ 1 <|> try_ 2 <|> try_ 3 <|> try_ 4

/-- All the sums and products with an ellipsis. -/
def sumEllipses (parse : List MTok → Option MT) : Nat → List MTok → List MTok
  | 0, ts => ts
  | f + 1, ts => match sumEllipsis parse ts <|> factorEllipsis parse ts with
    | some ts' => sumEllipses parse f ts'
    | none => ts

/-- `L X r\cdots r Y R` (`a_1<\cdots<a_m`, `2\le n_1<\cdots<n_k`): the tokens before and
after the ellipsis and its relation. -/
def chainEllipsis (ts : List MTok) : Option (List MTok × MTok × List MTok) := do
  let ds := depths ts
  let at_ (k : Nat) : MTok := ts.getD k (.sym 0)
  let k ← (List.range ts.length).find? fun k =>
    ds.getD k 1 == 0 && isDots (at_ (k + 1)) && (relOf (at_ k)).isSome && at_ (k + 2) == at_ k
  some (ts.take k, at_ k, ts.drop (k + 3))

/-! ### Upper and lower signs

`\pm` and `\mp` write two formulas as one. What the text says with them depends on their place:

* with a sign on the left side, the formula is one statement for each sign: `$x_\pm(c)=c\pm1$`, `$x\pm y\in A$`, and so is a bound: `$x\ne\pm1$`;
* a letter that is equal to an expression with a sign is one of the two: `$x=\pm1$`, `$x=\frac{-b\pm\sqrt{b^2-4ac}}{2a}$`;
* a set with a sign has both elements: `$\{\pm1\}$`.

Other places do not say it (`$x\pm y=z$`, `$x=\pm a\pm b$`): a finding. -/

def isSign (t : MTok) : Bool := t == .cmd w!"pm" || t == .cmd w!"mp"

/-- `\pm` and `\mp` read as `+` and `-` (`upper`), or as `-` and `+`. -/
def pmAs (upper : Bool) : List MTok → List MTok :=
  List.map fun t =>
    if t == .cmd w!"pm" then .sym (if upper then 43 else 45)
    else if t == .cmd w!"mp" then .sym (if upper then 45 else 43)
    else t

/-- What the signs of a formula say: nothing (there are none), the statements for the upper and for the lower signs, one of the two, or it is
not clear. -/
inductive Signs where
  | absent | both | either | unclear
  deriving DecidableEq

/-- The sides of a chain, each with the relation before it. With `deep`, also the relations inside parentheses count. -/
def sidesOf (deep : Bool) (ts : List MTok) : List (Option Rel × List MTok) :=
  let (out, r, cur) := (ts.zip (depths ts)).foldl (fun (acc : List (Option Rel × List MTok) × Option Rel × List MTok) (t : MTok × Int) =>
    match (if deep || t.2 == 0 then relOf t.1 else none) with
    | some r => (acc.1 ++ [(acc.2.1, acc.2.2.reverse)], some r, [])
    | none => (acc.1, acc.2.1, t.1 :: acc.2.2)) (([] : List (Option Rel × List MTok)), (none : Option Rel), ([] : List MTok))
  out ++ [(r, cur.reverse)]

/-- What the signs of one chain say. -/
def chainSigns (deep : Bool) (ts : List MTok) : Signs :=
  if !ts.any isSign then .absent else
  let equal (r : Option Rel) : Bool := r == some .eq || r == some .equiv
  let order (r : Option Rel) : Bool := [some .lt, some .le, some .gt, some .ge, some .ne].contains r
  -- (two signs that need not be the same, `\pm a\pm b`)
  let twice (s : List MTok) : Bool := (s.filter (· == .cmd w!"pm")).length ≥ 2 && !s.contains (.cmd w!"mp")
  -- (a sign between two terms or before one, not the one of a name, `x_\pm`)
  let applied (s : List MTok) : Bool :=
    ((((MTok.row :: s).zip s).zip (depths s)).any fun ((before, t), d) => isSign t && d == 0 && before != .sym 95 && before != .sym 94)
  -- (`15.80\pm1.33`: a measured value)
  let decimal (s : List MTok) : Bool := ((s.zip (s.drop 1)).zip (s.drop 2)).any fun ((a, b), c) => isDigitTok a && b == .sym 46 && isDigitTok c
  match sidesOf deep ts with
  | (_, first) :: rest@(_ :: _) =>
    let later := rest.filter fun s => s.2.any isSign
    if (first :: later.map (·.2)).any fun s => s.any isSign && decimal s then .unclear else
    if first.any isSign then
      (if later.isEmpty && (twice first || ((rest.head?.any fun s => equal s.1) && applied first)) then .unclear else .both)
    else match later with
      | [(r, s)] =>
        if equal r then (if twice s || (ts.zip (depths ts)).any (fun t => t.1 == .sym 44 && (deep || t.2 == 0)) then .unclear else .either)
        else if order r then .both else .unclear
      | _ => if later.all fun s => order s.1 then .both else .unclear
  | _ => .both

/-- What the signs of a formula say. A formula with connectives is one of each of its statements; there, a letter that is one of two values is not
clear. -/
def signsOf (ts : List MTok) : Signs :=
  if !ts.any isSign then .absent else
  let joins (t : MTok) : Bool := isCmdIn wConnectives t || t == .cmd w!"forall" || t == .cmd w!"exists" || t == .sym 58
  if !ts.any joins then chainSigns false ts else
  let pieces := ts.foldr (fun t acc => if joins t then [] :: acc else match acc with
    | p :: r => (t :: p) :: r
    | [] => [[t]]) [[]]
  if ts.contains (.cmd w!"exists") || pieces.any fun p => [.either, .unclear].contains (chainSigns true p) then .unclear else .both

/-- Whether a formula states nothing and has its signs only as marks of names, `Y^\pm_N`, `x_{\pm}`. -/
def onlyMarks (ts : List MTok) : Bool :=
  let script (t : MTok) : Bool := t == .sym 94 || t == .sym 95
  !(ts.any fun t => (relOf t).isSome) &&
    ((MTok.row :: .row :: ts).zip ((MTok.row :: ts).zip ts)).all fun (a, b, t) => !isSign t || script b || (b == .lb && script a)

/-- `x=\pm1`: the formula with the upper sign or the one with the lower. -/
def oneSign (ts : List MTok) : List MTok := pmAs true ts ++ [.cmd w!"lor"] ++ pmAs false ts

/-- The mark of a formula whose signs do not say what is meant (a finding of `Elab.term`). -/
def twoSigns : MT := .app (.id w!"@twosigns") [.num 0]

/-- `(1)\ge(2)`, `\lambda=(5)`: a side of a relation that is a numeral in parentheses. -/
def numeralSide (ts : List MTok) : Bool :=
  let alone (s : List MTok) : Bool := match s with
    | .sym 40 :: r => r.getLast? == some (.sym 41) && r.length ≥ 2 && r.dropLast.all isDigitTok
    | _ => false
  ts.contains (.sym 40) && (match sidesOf false ts with | sides@(_ :: _ :: _) => sides.any fun s => alone s.2 | _ => false)

/-- The mark of such a formula (a finding of `Elab.term`). -/
def labelSide : MT := .app (.id w!"@labelside") [.num 0]

/-- `\{\pm1\}`, `\{0,\pm a\}`: a set with the elements for both signs. -/
def signSets : Nat → List MTok → List MTok
  | 0, ts => ts
  | _ + 1, [] => []
  | f + 1, t :: ts =>
    if t != .setl || !ts.any isSign then t :: signSets f ts else
    match untilSetr (ts.length + 1) 0 [] ts with
    | none => t :: signSets f ts
    | some (inner, rest) =>
      let parts := commaParts (inner.length + 1) 0 [] inner []
      let builds := (inner.zip (depths inner)).any fun t => t.2 == 0 && (t.1 == .sym 58 || t.1 == .cmd w!"mid")
      if !inner.any isSign || builds || parts.any fun p => (p.filter isSign).length ≥ 2 then t :: signSets f ts else
      let value (upper : Bool) (p : List MTok) : List MTok := match pmAs upper p with
        | .sym 43 :: r => r
        | r => r
      let elements := parts.flatMap fun p => if p.any isSign then [value true p, value false p] else [p]
      .setl :: ((elements.intersperse [.sym 44]).flatten ++ .setr :: signSets f rest)

/-- The mark at the start of a formula that is a condition of its own and no object of the range before it: `$n>5$` in `$n=k^2$ for some integer $k$
and $n>5$` about a number `n` in force (`Compile.conditionsBehindRange`). No binder reads a formula with this mark. -/
def alsoMark : Codes := w!"@also"

def hasAlso (ts : List MTok) : Bool := ts.head? == some (.cmd alsoMark)

/-- A formula without the mark. -/
def dropAlso (ts : List MTok) : List MTok := if hasAlso ts then ts.drop 1 else ts

def parseFormula (ts : List MTok) : Option MT :=
  let ts := dropAlso ts
  if numeralSide ts then some labelSide else
  let ts := if ts.any isSign then signSets (ts.length + 1) ts else ts
  match signsOf ts with
  | .unclear => some twoSigns
  | signs =>
  let ts := if signs == .either then oneSign ts else ts
  -- (`$\sim$` alone: the symbol as a name, `Let $\sim$ be an equivalence relation on $X$.`)
  -- (and every other symbol that is a name where it stands alone, `$\preceq$`, `$\star$`)
  let lone : Option MT := match ts with
    | [.cmd n] => if nameSyms.contains n then some (.id ([92] ++ n)) else none
    | _ => none
  if lone.isSome then lone else
  let ts := modToks (ts.length + 1) [] (barsOfSets (divergenceToks ts))
  -- (a formula without dots has none of them)
  let ts := if !ts.any isDots then ts else
    sumEllipses (fun ts => match runAll .top ts with | some (m, []) => some m | _ => none) 8 ts
  let plain (ts : List MTok) : Option MT :=
    match runAll .top ts with
    -- the left side of a definition, `\Phi^2(C)\coloneqq e`: a symbol with a numeral as
    -- superscript and its arguments, not a product
    | some (.chain (.mul (.sup (.id k) (.num n)) y) ((.defeq, rhs) :: more), []) =>
      some (.chain (.app (.sup (.id k) (.num n)) (match y with | .tuple as => as | a => [a])) ((.defeq, rhs) :: more))
    | some (x, []) => some x
    | _ => if ts.any (isCmdIn wConnectives) then logic (ts.length + 2) ts else none
  match (if ts.any isDots then chainEllipsis ts else none) with
  | some (left, r, right) => do
    -- `X` ends the left part, `Y` begins the right one (each up to a relation)
    let lds := depths left
    let rds := depths right
    let isRel (t : MTok) : Bool := (relOf t).isSome
    -- (the terms of the chain before the dots, back to another relation)
    let rels := (List.range left.length).filter fun j => lds.getD j 1 == 0 && isRel (left.getD j (.sym 0))
    let own := (rels.reverse.takeWhile fun j => left.getD j (.sym 0) == r).reverse
    let xs := (rels.filter (!own.contains ·)).getLast?.map (· + 1) |>.getD 0
    let shown := ((xs :: own.map (· + 1)).zip (own ++ [left.length])).map fun (i, j) => (left.take j).drop i
    let ye := ((List.range right.length).find? fun j => rds.getD j 1 == 0 && isRel (right.getD j (.sym 0))).getD right.length
    let y := right.take ye
    let after' := (right.drop (ye + 1))
    let next : Option (List MTok) := if right.getD ye (.sym 0) != r then none else
      let ds' := depths after'
      some (after'.take (((List.range after'.length).find? fun j => ds'.getD j 1 == 0 && isRel (after'.getD j (.sym 0))).getD after'.length))
    let p ← pattern plain false true ts shown y next
    let v := p.v
    let tmpl := p.tmpl
    -- (what is before the terms, with the first of them)
    let skip := shown.length - p.count
    let first := xs + (((shown.take (skip + 1)).map (·.length + 1)).foldl (· + ·) 0) - 1
    let next := tmpl.flatMap fun t => if t == .id v then [.lb, .id v, .sym 43, .digit 1, .rb] else [t]
    let rel ← relOf r
    let e ← plain tmpl
    let e1 ← plain next
    let lo ← plain p.lo
    let hi ← plain p.hi
    -- each term and the next: for every integer `i` with `lo ≤ i < hi`
    let step := MT.quant true [v] (.setOf (.id v) (.id w!"\\mathbb{Z}") [.chain lo [(.le, .id v), (.lt, hi)]])
      (if p.down then .chain e1 [(rel, e)] else .chain e [(rel, e1)])
    let before ← if xs == 0 && skip == 0 then some [] else (plain (left.take first)).map ([·])
    let after ← if ye == right.length then some [] else (plain right).map ([·])
    some (.conj (before ++ [step] ++ after))
  | none => plain ts

def joinRows : List MT → Option (List MT)
  | [] => some []
  | x :: rest => do
    let rs ← joinRows rest
    match rs with
    | .chain (.id []) more :: rs' =>
      match x with
      | .chain y acc => some (.chain y (acc ++ more) :: rs')
      | y => some (.chain y more :: rs')
    | _ => some (x :: rs)

/-- Parse the content of a display or inline formula. A formula with `\pm` or `\mp` stands for two formulas,
the upper and the lower signs: `x_\pm(c)\coloneqq c\pm1` defines `x_+` and `x_-`; `x=\pm1` says one of the two (`signsOf`). -/
def parseDisplay (ts : List MTok) : Option MT := do
  let ts := modToks (ts.length + 1) [] (barsOfSets (stripEnv ts))
  let ts := if ts.any isSign then signSets (ts.length + 1) ts else ts
  -- the punctuation that ends a display (`u(\cdot,0)=0,\tag{1.1}`)
  let ts := match ts.reverse with
    | .sym 44 :: r | .sym 46 :: r | .sym 59 :: r => r.reverse
    | _ => ts
  let parts := splitTop (ts.length + 1) [] ts 0 []
  let parts := parts.filter (!·.isEmpty)
  -- (a part that begins with a relation goes on with the statement before it)
  let groups : List (List (List MTok)) := if !ts.any isSign then [] else parts.foldl (fun acc p =>
    match acc.getLast? with
    | some g => if (p.head?.bind relOf).isSome then acc.dropLast ++ [g ++ [p]] else acc ++ [[p]]
    | none => [[p]]) []
  let signs := groups.map fun g => signsOf g.flatten
  if signs.contains .unclear || (signs.contains .either && (signs.filter (· != .absent)).length ≥ 2) then some twoSigns else
  let parts := if signs.contains .either then (groups.zip signs).flatMap fun (g, s) => if s == .either then [g.flatten] else g
    else if !signs.isEmpty then parts.map (pmAs true) ++ parts.map (pmAs false) else parts
  -- `φ, \text{equivalently} ψ`
  match parts with
  | [p, [.text w], q] =>
    if w == w!"equivalently" then do
      let a ← parseFormula p
      let b ← parseFormula q
      some (.equiv a b)
    else none
  | _ => do
  let ms ← parts.mapM fun p =>
    match p with
    | [.text w] => some (MT.text w)
    | t :: _ => if (relOf t).isSome then parseFormula (.id [] :: p) else parseFormula p
    | [] => none
  let ms ← joinRows ms
  match ms with
  | [m] => some m
  | ms => some (.conj ms)

/-- Function signature `f : A \to B`. -/
def parseSig (ts : List MTok) : Option MT := do
  let i ← ts.findIdx? (· == .sym 58)
  let j ← ts.findIdx? (· == .cmd w!"to")
  let name ← parseFormula (ts.take i)
  let dom ← parseFormula ((ts.drop (i + 1)).take (j - i - 1))
  let cod ← parseFormula (ts.drop (j + 1))
  some (.sig name dom cod)

end Math
end Leanify
