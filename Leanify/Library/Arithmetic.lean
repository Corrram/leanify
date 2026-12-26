import Leanify.Library.Numbers

/-! # Vocabulary: arithmetic functions

The functions of elementary number theory, of positive integers: Euler's totient function,
the Möbius function, the number and the sums of powers of the divisors, the number of prime
factors, the prime-counting function, the `n`th prime, `p`-adic valuations, multiplicative
orders and sums of digits; perfect, abundant and deficient numbers; multiplicative
functions and the Dirichlet convolution.

A function is a notion of its own (`Let $\varphi$ denote Euler's totient function.`), and
so is its value (`the number of divisors of $n$`); an article fixes its notation itself
(`We write $\tau(n)$ for the number of divisors of $n$.`). The functions of Mathlib are
constants, interpreted by `Leanify/Library/ArithmeticModel.lean`; multiplicativity and the
Dirichlet convolution are terms of the core language. Primes, divisibility and the greatest
common divisor are in the field `numbers`. -/

namespace Leanify.Arithmetic
open Build Core

/-! The indices of the constants (apart from the names of their meanings). -/
namespace Const
def totient : Nat := 0
def moebius : Nat := 1
def numDivisors : Nat := 2
def sigma : Nat := 3
def primeCounting : Nat := 4
def nthPrime : Nat := 5
def omega : Nat := 6
def bigOmega : Nat := 7
def padicVal : Nat := 8
def orderMod : Nat := 9
def digitSum : Nat := 10
def primorial : Nat := 11
def jacobi : Nat := 12
def ack : Nat := 13
def natLog : Nat := 14
def natClog : Nat := 15
def primeCountingLt : Nat := 16
def properDivisorSum : Nat := 17
def numProperDivisors : Nat := 18
def maxPrimeFac : Nat := 19
def lcmUpto : Nat := 20
def nthRoot : Nat := 21
def gcdA : Nat := 22
def gcdB : Nat := 23
def abundancyIndex : Nat := 24
def carmichael : Nat := 25
def semiprime : Nat := 26
def weird : Nat := 27
def pseudoperfect : Nat := 28
def fermatPsp : Nat := 29
def probablePrime : Nat := 30
def almostPrime : Nat := 31
def fundamentalDiscr : Nat := 32
def hyperop : Nat := 33
def pair : Nat := 34
def lucasLehmer : Nat := 35
def bitLength : Nat := 36
def unpairFst : Nat := 37
def unpairSnd : Nat := 38
def padicValZ : Nat := 39
def padicValQ : Nat := 40
def padicNormQ : Nat := 41
def intSqrt : Nat := 42
def intLog : Nat := 43
def intClog : Nat := 44
def floorRoot : Nat := 45
def ceilRoot : Nat := 46
def divMaxPow : Nat := 47
def greatestFib : Nat := 48
def bitAnd : Nat := 49
def bitOr : Nat := 50
def bitXor : Nat := 51
def bitDiff : Nat := 52
def bitNot : Nat := 53
def ratSqrt : Nat := 54
def atMostAlmostPrime : Nat := 55
def pellX : Nat := 56
def pellY : Nat := 57
def bernoulliPos : Nat := 58
def smooth : Nat := 59
end Const
open Const

def posIntDom : Option Tm := some posInt
def natDom : Option Tm := some nonnegInt

/-- `a` and `n` have no common divisor but `±1`. -/
def coprime (a n : B) : B :=
  allInt fun d => imp (and (divides d a) (divides d n)) (or (eq d (num 1)) (eq d (neg (num 1))))

/-- A function of positive integers, as a real function defined on them. -/
def posFn (c : Nat) : Tm := close <| lamT .real (fun n => and (isInt n) (lt (num 0) n)) fun n => app (const c) n

/-- `σ(n)`, the sum of the divisors. -/
def sigma1 (n : B) : B := app2 (const sigma) (num 1) n

def perfect : Tm := predR fun n => and (and (isInt n) (lt (num 0) n)) (eq (sigma1 n) (mul (num 2) n))
def abundant : Tm := predR fun n => and (and (isInt n) (lt (num 0) n)) (lt (mul (num 2) n) (sigma1 n))
def deficient : Tm := predR fun n => and (and (isInt n) (lt (num 0) n)) (lt (sigma1 n) (mul (num 2) n))

/-- A prime of the form `2^k - 1`. -/
def mersenne : Tm := predR fun p =>
  and (Numbers.isPrime p) (exR fun k => and (isNat k) (eq p (sub (app2 (prim .rpow) (num 2) k) (num 1))))

/-- `f(1) = 1` and `f(mn) = f(m) f(n)` for coprime positive integers `m`, `n`. -/
def multiplicative : Tm := close <| lamT Ty.rfun (fun _ => tt) fun f =>
  and (eq (app f (num 1)) (num 1)) (allR fun m => allR fun n =>
    imp (and (and (and (isInt m) (lt (num 0) m)) (and (isInt n) (lt (num 0) n))) (coprime m n))
      (eq (app f (mul m n)) (mul (app f m) (app f n))))

/-- `f(1) = 1` and `f(mn) = f(m) f(n)` for all positive integers `m`, `n`. -/
def completelyMultiplicative : Tm := close <| lamT Ty.rfun (fun _ => tt) fun f =>
  and (eq (app f (num 1)) (num 1)) (allR fun m => allR fun n =>
    imp (and (and (isInt m) (lt (num 0) m)) (and (isInt n) (lt (num 0) n)))
      (eq (app f (mul m n)) (mul (app f m) (app f n))))

/-- `(f * g)(n) = ∑_{d ∣ n} f(d) g(n/d)` for positive integers `n`. -/
def dirichlet : Tm := close <| lamT Ty.rfun (fun _ => tt) fun f => lamT Ty.rfun (fun _ => tt) fun g =>
  lamT .real (fun n => and (isInt n) (lt (num 0) n)) fun n =>
    app (app (app (prim .finSum) (num 1)) n) (lamR fun d =>
      cases (divides d n) (mul (app f d) (app g (div n d))) (num 0))

def fn1 (name : Phrase) (c : Nat) (doc : String) : Notion :=
  { name, value := posFn c, ty := Ty.rfun, doc }

def of1 (name : Phrase) (value : Tm) (dom : Option Tm) (doc : String) : Notion :=
  { name, value, ty := .real ⟶ .real, doms := [dom], doc }

def of2 (name : Phrase) (value : Tm) (d1 d2 : Option Tm) (doc : String) : Notion :=
  { name, value, ty := .real ⟶ .real ⟶ .real, doms := [d1, d2], doc }

def sigmaOf : Tm := close <| lamR fun n => sigma1 n

/-- The multiplicative order of `a` modulo `n`, for `a` coprime to `n`. -/
def order : Tm := close <| lamT .real (fun a => isInt a) fun a =>
  lamT .real (fun n => and (isInt n) (lt (num 0) n)) fun n =>
    guard (coprime a n) (app2 (const orderMod) a n)

def digits10 : Tm := close <| lamR fun n => app2 (const digitSum) (num 10) n

/-- `n ∈ ℤ`, `n ≥ 0`. -/
def natP (n : B) : B := and (isInt n) (le (num 0) n)
/-- A natural number with the property `c` of Mathlib. -/
def natPred (c : Nat) : Tm := predR fun n => and (natP n) (app (const c) n)
/-- A base: an integer `b ≥ 2`. -/
def baseDom : Option Tm := some (predR fun b => and (isInt b) (le (num 2) b))
/-- An integer `n ≥ 2`. -/
def atLeastTwo : Option Tm := some (predR fun n => and (isInt n) (le (num 2) n))

def vocab : Vocab where
  consts := [.real ⟶ .real, .real ⟶ .real, .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real,
    .real ⟶ .real, .real ⟶ .real, .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real ⟶ .real,
    .real ⟶ .real ⟶ .real, .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real ⟶ .real,
    .real ⟶ .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real, .real ⟶ .real, .real ⟶ .real, .real ⟶ .real,
    .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real,
    .real ⟶ .prop, .real ⟶ .prop, .real ⟶ .prop, .real ⟶ .prop, .real ⟶ .real ⟶ .prop, .real ⟶ .real ⟶ .prop,
    .real ⟶ .real ⟶ .prop, .real ⟶ .prop, .real ⟶ .real ⟶ .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real,
    .real ⟶ .real, .real ⟶ .real, .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real ⟶ .real,
    .real ⟶ .real ⟶ .real, .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real ⟶ .real,
    .real ⟶ .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real, .real ⟶ .real, .real ⟶ .real ⟶ .prop, .real ⟶ .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real, .real ⟶ .real ⟶ .prop]
  constNames := [w!"\\varphi", w!"\\mu", w!"\\tau", w!"\\sigma_{#1}(#2)", w!"\\pi", w!"p_{#}",
    w!"\\omega", w!"\\Omega", w!"\\nu_{#1}(#2)", w!"\\operatorname{ord}_{#2}(#1)", w!"\\operatorname{s}_{#1}(#2)",
    w!"\\operatorname{primorial}(#)", w!"\\left(\\frac{#1}{#2}\\right)_{\\mathrm{J}}", w!"\\operatorname{A}(#1,#2)",
    w!"\\operatorname{log}_{#1}(#2)", w!"\\operatorname{clog}_{#1}(#2)", w!"\\pi'", w!"\\operatorname{aliquot}",
    w!"\\operatorname{properDivisors}", w!"\\operatorname{P}^{+}", w!"\\operatorname{lcmUpto}", w!"\\operatorname{root}_{#1}(#2)",
    w!"\\operatorname{gcdA}(#1,#2)", w!"\\operatorname{gcdB}(#1,#2)", w!"\\operatorname{abundancy}",
    w!"\\operatorname{Carmichael}", w!"\\operatorname{Semiprime}", w!"\\operatorname{Weird}",
    w!"\\operatorname{Pseudoperfect}", w!"\\operatorname{FermatPsp}(#1,#2)", w!"\\operatorname{ProbablePrime}(#1,#2)",
    w!"\\operatorname{AlmostPrime}(#1,#2)", w!"\\operatorname{FundamentalDiscr}", w!"\\operatorname{hyperop}",
    w!"\\operatorname{pair}(#1,#2)", w!"\\operatorname{LL}", w!"\\operatorname{size}", w!"\\operatorname{unpair}_{1}",
    w!"\\operatorname{unpair}_{2}", w!"\\nu^{\\mathbb{Z}}_{#1}(#2)", w!"\\nu^{\\mathbb{Q}}_{#1}(#2)",
    w!"\\lvert #2\\rvert_{#1}", w!"\\operatorname{isqrt}", w!"\\lfloor\\log_{#1}(#2)\\rfloor",
    w!"\\lceil\\log_{#1}(#2)\\rceil",
    w!"\\operatorname{floorRoot}_{#1}(#2)",
    w!"\\operatorname{ceilRoot}_{#1}(#2)",
    w!"\\operatorname{divMaxPow}(#1,#2)",
    w!"\\operatorname{greatestFib}",
    w!"\\operatorname{land}(#1,#2)",
    w!"\\operatorname{lor}(#1,#2)",
    w!"\\operatorname{xor}(#1,#2)",
    w!"\\operatorname{ldiff}(#1,#2)",
    w!"\\operatorname{lnot}",
    w!"\\operatorname{ratsqrt}",
    w!"\\operatorname{AtMostAlmostPrime}(#1,#2)",
    w!"\\operatorname{x}_{#2}(#1)",
    w!"\\operatorname{y}_{#2}(#1)",
    w!"\\operatorname{B}^{+}", w!"\\operatorname{Smooth}(#1,#2)"]
  constLean := [w!"Leanify.Arithmetic.totient", w!"Leanify.Arithmetic.moebius",
    w!"Leanify.Arithmetic.numDivisors", w!"Leanify.Arithmetic.sigma", w!"Leanify.Arithmetic.primeCounting",
    w!"Leanify.Arithmetic.nthPrime", w!"Leanify.Arithmetic.omega", w!"Leanify.Arithmetic.bigOmega",
    w!"Leanify.Arithmetic.padicVal", w!"Leanify.Arithmetic.orderMod", w!"Leanify.Arithmetic.digitSum",
    w!"Leanify.Arithmetic.primorial", w!"Leanify.Arithmetic.jacobi", w!"Leanify.Arithmetic.ack",
    w!"Leanify.Arithmetic.natLog", w!"Leanify.Arithmetic.natClog", w!"Leanify.Arithmetic.primeCountingLt",
    w!"Leanify.Arithmetic.properDivisorSum", w!"Leanify.Arithmetic.numProperDivisors", w!"Leanify.Arithmetic.maxPrimeFac",
    w!"Leanify.Arithmetic.lcmUpto", w!"Leanify.Arithmetic.nthRoot", w!"Leanify.Arithmetic.gcdA",
    w!"Leanify.Arithmetic.gcdB", w!"Leanify.Arithmetic.abundancyIndex", w!"Leanify.Arithmetic.IsCarmichaelNumber",
    w!"Leanify.Arithmetic.IsSemiprimeNumber", w!"Leanify.Arithmetic.IsWeirdNumber", w!"Leanify.Arithmetic.IsPseudoperfectNumber",
    w!"Leanify.Arithmetic.IsFermatPseudoprime", w!"Leanify.Arithmetic.IsProbablePrimeTo", w!"Leanify.Arithmetic.IsAlmostPrimeOf",
    w!"Leanify.Arithmetic.IsFundamentalDiscriminant", w!"Leanify.Arithmetic.hyperop", w!"Leanify.Arithmetic.pair",
    w!"Leanify.Arithmetic.lucasLehmer", w!"Leanify.Arithmetic.bitLength", w!"Leanify.Arithmetic.unpairFst",
    w!"Leanify.Arithmetic.unpairSnd", w!"Leanify.Arithmetic.padicValZ", w!"Leanify.Arithmetic.padicValQ",
    w!"Leanify.Arithmetic.padicNormQ", w!"Leanify.Arithmetic.intSqrt", w!"Leanify.Arithmetic.intLog",
    w!"Leanify.Arithmetic.intClog",
    w!"Leanify.Arithmetic.floorRoot",
    w!"Leanify.Arithmetic.ceilRoot",
    w!"Leanify.Arithmetic.divMaxPow",
    w!"Leanify.Arithmetic.greatestFib",
    w!"Leanify.Arithmetic.bitAnd",
    w!"Leanify.Arithmetic.bitOr",
    w!"Leanify.Arithmetic.bitXor",
    w!"Leanify.Arithmetic.bitDiff",
    w!"Leanify.Arithmetic.bitNot",
    w!"Leanify.Arithmetic.ratSqrt",
    w!"Leanify.Arithmetic.IsAtMostAlmostPrimeOf",
    w!"Leanify.Arithmetic.pellX",
    w!"Leanify.Arithmetic.pellY",
    w!"Leanify.Arithmetic.bernoulliPos", w!"Leanify.Arithmetic.IsSmoothBelow"]
  modules := [w!"Leanify.Library.ArithmeticModel"]
  nouns := [
    noun phrase!"perfect number" phrase!"perfect numbers" perfect
      "a positive integer equal to the sum of its proper divisors: `σ(n) = 2n` (Mathlib `Nat.Perfect`)",
    noun phrase!"Mersenne prime" phrase!"Mersenne primes" mersenne "a prime `2^k - 1`",
    { sing := phrase!"arithmetic function", plural := phrase!"arithmetic functions", ty := Ty.rfun,
      pred := close (lamT Ty.rfun (fun _ => tt) fun _ => tt),
      doc := "a function of the positive integers, as a real function (Mathlib `ArithmeticFunction`)" },
    noun phrase!"Carmichael number" phrase!"Carmichael numbers" (natPred carmichael)
      "a composite `n > 2` with `b^{n-1} ≡ 1 (mod n)` for every `b` coprime to `n` (Mathlib `Nat.IsCarmichael`)",
    noun phrase!"semiprime" phrase!"semiprimes" (natPred semiprime)
      "a product of two primes, not necessarily distinct (Mathlib `Nat.IsSemiprime`)",
    noun phrase!"weird number" phrase!"weird numbers" (natPred weird)
      "abundant, and not the sum of any set of its proper divisors (Mathlib `Nat.Weird`)",
    noun phrase!"pseudoperfect number" phrase!"pseudoperfect numbers" (natPred pseudoperfect)
      "a positive integer that is the sum of some of its proper divisors (Mathlib `Nat.Pseudoperfect`)",
    noun phrase!"semiperfect number" phrase!"semiperfect numbers" (natPred pseudoperfect)
      "a pseudoperfect number (Mathlib `Nat.Pseudoperfect`)",
    noun phrase!"fundamental discriminant" phrase!"fundamental discriminants"
      (predR fun d => and (isInt d) (app (const fundamentalDiscr) d))
      "an integer `D ≡ 0, 1 (mod 4)` that is primitive: no odd prime square divides it, and `D/4 ≡ 2, 3 (mod 4)` when `4 ∣ D` (Mathlib `Int.IsFundamentalDiscr`)"]
  mods := [
    adj phrase!"perfect" perfect "`σ(n) = 2n` (Mathlib `Nat.Perfect`)",
    adj phrase!"abundant" abundant "`σ(n) > 2n`",
    adj phrase!"deficient" deficient "`σ(n) < 2n`",
    { phrase := phrase!"multiplicative", prenominal := true, ty := Ty.rfun, pred := multiplicative,
      doc := "`f(1) = 1`, `f(mn) = f(m)f(n)` for coprime positive integers (Mathlib `ArithmeticFunction.IsMultiplicative`)" },
    { phrase := phrase!"completely multiplicative", prenominal := true, ty := Ty.rfun, pred := completelyMultiplicative,
      doc := "`f(1) = 1`, `f(mn) = f(m)f(n)` for all positive integers" },
    { phrase := phrase!"Fermat pseudoprime to base $v$", prenominal := false, ty := .real,
      pred := close <| lamR fun b => lamR fun n => and (and (natP n) (and (isInt b) (le (num 1) b))) (app2 (const fermatPsp) n b),
      doc := "a composite `n > 1` with `n ∣ b^{n-1} - 1`, for a positive integer `b` (Mathlib `Nat.FermatPsp`)" },
    { phrase := phrase!"probable prime to base $v$", prenominal := false, ty := .real,
      pred := close <| lamR fun b => lamR fun n => and (and (natP n) (and (isInt b) (le (num 1) b))) (app2 (const probablePrime) n b),
      doc := "`n ∣ b^{n-1} - 1`, for a positive integer `b` (Mathlib `Nat.ProbablePrime`)" },
    { phrase := phrase!"$v$-almost prime", prenominal := false, ty := .real,
      pred := close <| lamR fun k => lamR fun n => and (and (natP n) (natP k)) (app2 (const almostPrime) k n),
      doc := "with exactly `k` prime factors counted with multiplicity (Mathlib `Nat.IsAlmostPrime`)" },
    { phrase := phrase!"with at most $v$ prime factors", prenominal := false, ty := .real,
      pred := close <| lamR fun k => lamR fun n => and (and (natP n) (natP k)) (app2 (const atMostAlmostPrime) k n),
      doc := "nonzero with at most `k` prime factors counted with multiplicity (Mathlib `Nat.IsAtMostAlmostPrime`)" },
    { phrase := phrase!"with all prime factors less than $v$", prenominal := false, ty := .real,
      pred := close <| lamR fun k => lamR fun n => and (and (natP n) (natP k)) (app2 (const smooth) k n),
      doc := "a nonzero natural number whose prime factors are all less than `k` (Mathlib `Nat.smoothNumbers k`)" }]
  notions := [
    fn1 phrase!"Euler's totient function" totient "`φ(n)`, the integers in `[1, n]` coprime to `n` (Mathlib `Nat.totient`)",
    fn1 phrase!"Möbius function" moebius "`μ(n)` (Mathlib `ArithmeticFunction.moebius`)",
    fn1 phrase!"Moebius function" moebius "`μ(n)` (Mathlib `ArithmeticFunction.moebius`)",
    fn1 phrase!"divisor counting function" numDivisors "`τ(n)`, the number of positive divisors (Mathlib `Nat.divisors`)",
    { name := phrase!"prime-counting function", value := .const primeCounting, ty := Ty.rfun,
      doc := "`π(x)`, the number of primes `≤ x` (Mathlib `Nat.primeCounting`)" },
    { name := phrase!"prime counting function", value := .const primeCounting, ty := Ty.rfun,
      doc := "`π(x)`, the number of primes `≤ x` (Mathlib `Nat.primeCounting`)" },
    of1 phrase!"number of divisors of $v$" (.const numDivisors) posIntDom
      "the number of positive divisors (Mathlib `(Nat.divisors n).card`)",
    of1 phrase!"number of positive divisors of $v$" (.const numDivisors) posIntDom
      "the number of positive divisors (Mathlib `(Nat.divisors n).card`)",
    of1 phrase!"sum of the divisors of $v$" sigmaOf posIntDom "`σ(n)` (Mathlib `ArithmeticFunction.sigma 1`)",
    of1 phrase!"sum of the positive divisors of $v$" sigmaOf posIntDom "`σ(n)` (Mathlib `ArithmeticFunction.sigma 1`)",
    of1 phrase!"sum of divisors of $v$" sigmaOf posIntDom "`σ(n)` (Mathlib `ArithmeticFunction.sigma 1`)",
    of2 phrase!"sum of the $v$th powers of the divisors of $v$" (.const sigma) natDom posIntDom
      "`σ_k(n)` (Mathlib `ArithmeticFunction.sigma k`)",
    of1 phrase!"number of primes not exceeding $v$" (.const primeCounting) none "`π(x)` (Mathlib `Nat.primeCounting`)",
    of1 phrase!"number of primes at most $v$" (.const primeCounting) none "`π(x)` (Mathlib `Nat.primeCounting`)",
    of1 phrase!"number of primes less than or equal to $v$" (.const primeCounting) none
      "`π(x)` (Mathlib `Nat.primeCounting`)",
    of1 phrase!"$v$th prime" (.const nthPrime) posIntDom "`p_1 = 2`, `p_2 = 3`, … (Mathlib `Nat.nth Nat.Prime (n - 1)`)",
    of1 phrase!"$v$th prime number" (.const nthPrime) posIntDom "`p_1 = 2`, `p_2 = 3`, … (Mathlib `Nat.nth Nat.Prime (n - 1)`)",
    of1 phrase!"number of distinct prime factors of $v$" (.const omega) posIntDom
      "`ω(n)` (Mathlib `ArithmeticFunction.cardDistinctFactors`)",
    of1 phrase!"number of distinct prime divisors of $v$" (.const omega) posIntDom
      "`ω(n)` (Mathlib `ArithmeticFunction.cardDistinctFactors`)",
    of1 phrase!"number of prime factors of $v$ counted with multiplicity" (.const bigOmega) posIntDom
      "`Ω(n)` (Mathlib `ArithmeticFunction.cardFactors`)",
    of2 phrase!"$v$-adic valuation of $v$" (.const padicVal) (some Numbers.prime) posIntDom
      "the exponent of the prime `p` in `n` (Mathlib `padicValNat`)",
    { name := phrase!"multiplicative order of $v$ modulo $v$", value := order, ty := .real ⟶ .real ⟶ .real,
      doc := "the least `k ≥ 1` with `a^k ≡ 1 (mod n)`, for `a` coprime to `n` (Mathlib `orderOf` in `ZMod n`)" },
    { name := phrase!"order of $v$ modulo $v$", value := order, ty := .real ⟶ .real ⟶ .real,
      doc := "the least `k ≥ 1` with `a^k ≡ 1 (mod n)`, for `a` coprime to `n` (Mathlib `orderOf` in `ZMod n`)" },
    of1 phrase!"sum of the digits of $v$" digits10 natDom "in base 10 (Mathlib `(Nat.digits 10 n).sum`)",
    of2 phrase!"sum of the digits of $v$ in base $v$" (close <| lamR fun n => lamR fun b => app2 (const digitSum) b n)
      natDom (some (predR fun b => and (isInt b) (le (num 2) b))) "(Mathlib `(Nat.digits b n).sum`)",
    of1 phrase!"primorial of $v$" (.const primorial) natDom
      "the product of the primes `≤ n` (Mathlib `primorial`)",
    of2 phrase!"Jacobi symbol of $v$ over $v$" (.const jacobi) (some (predR isInt))
      (some (predR fun b => and (lt (num 0) b) (and (isInt b) (exR fun k => and (isInt k) (eq b (add (mul (num 2) k) (num 1)))))))
      "`(a/n)` for an integer `a` and an odd positive integer `n` (Mathlib `jacobiSym`)",
    of2 phrase!"Ackermann function of $v$ and $v$" (.const ack) natDom natDom
      "`A(m, n)` for natural numbers (Mathlib `ack`)",
    { name := phrase!"Dirichlet convolution of $v$ and $v$", value := dirichlet, ty := Ty.rfun ⟶ Ty.rfun ⟶ Ty.rfun,
      doc := "`(f * g)(n) = ∑_{d ∣ n} f(d) g(n/d)` (Mathlib `ArithmeticFunction` multiplication)" },
    of2 phrase!"integer logarithm of $v$ to the base $v$" (close <| lamR fun n => lamR fun b => app2 (const natLog) b n)
      posIntDom baseDom "the largest `k` with `b^k ≤ n` (Mathlib `Nat.log b n`)",
    of2 phrase!"upper integer logarithm of $v$ to the base $v$" (close <| lamR fun n => lamR fun b => app2 (const natClog) b n)
      posIntDom baseDom "the least `k` with `n ≤ b^k` (Mathlib `Nat.clog b n`)",
    of1 phrase!"number of primes below $v$" (.const primeCountingLt) natDom
      "`π(n - 1)`, the primes `p < n` (Mathlib `Nat.primeCounting'`)",
    of1 phrase!"sum of the proper divisors of $v$" (.const properDivisorSum) posIntDom
      "`σ(n) - n`, the aliquot sum (Mathlib `∑ d ∈ Nat.properDivisors n, d`)",
    of1 phrase!"number of proper divisors of $v$" (.const numProperDivisors) posIntDom
      "the positive divisors other than `n` (Mathlib `(Nat.properDivisors n).card`)",
    of1 phrase!"largest prime factor of $v$" (.const maxPrimeFac) atLeastTwo
      "the greatest prime dividing `n`, for `n ≥ 2` (Mathlib `Nat.maxPrimeFac`)",
    of1 phrase!"greatest prime factor of $v$" (.const maxPrimeFac) atLeastTwo
      "the greatest prime dividing `n`, for `n ≥ 2` (Mathlib `Nat.maxPrimeFac`)",
    of1 phrase!"least common multiple of the first $v$ positive integers" (.const lcmUpto) natDom
      "`lcm(1, 2, …, n)` (Mathlib `Nat.lcmUpto`)",
    of2 phrase!"$v$th integer root of $v$" (.const nthRoot) posIntDom natDom
      "`⌊n^{1/k}⌋`, the largest `r` with `r^k ≤ n` (Mathlib `Nat.nthRoot k n`)",
    of2 phrase!"first Bézout coefficient of $v$ and $v$" (.const gcdA) natDom natDom
      "the `x` of the extended Euclidean algorithm, `gcd(a, b) = a x + b y` (Mathlib `Nat.gcdA`)",
    of2 phrase!"second Bézout coefficient of $v$ and $v$" (.const gcdB) natDom natDom
      "the `y` of the extended Euclidean algorithm, `gcd(a, b) = a x + b y` (Mathlib `Nat.gcdB`)",
    of1 phrase!"abundancy index of $v$" (.const abundancyIndex) posIntDom
      "`σ(n)/n` (Mathlib `Nat.abundancyIndex`)",
    { name := phrase!"$v$th hyperoperation of $v$ and $v$", value := .const hyperop, ty := .real ⟶ .real ⟶ .real ⟶ .real,
      doms := [natDom, natDom, natDom],
      doc := "`H_0(m, k) = k + 1`, `H_1 = +`, `H_2 = ·`, `H_3` the power, … (Mathlib `hyperoperation`)" },
    of2 phrase!"Szudzik pairing of $v$ and $v$" (.const pair) natDom natDom
      "`b² + a` if `a < b`, else `a² + a + b`: a bijection `ℕ × ℕ → ℕ` (Mathlib `Nat.pair`)",
    of1 phrase!"$v$th term of the Lucas-Lehmer sequence" (.const lucasLehmer) natDom
      "`s_0 = 4`, `s_{i+1} = s_i² - 2` (Mathlib `LucasLehmer.s`)",
    of1 phrase!"bit length of $v$" (.const bitLength) natDom
      "the number of binary digits, `0` for `0` (Mathlib `Nat.size`)",
    of1 phrase!"first component of the Szudzik unpairing of $v$" (.const unpairFst) natDom
      "the `a` with `n` the Szudzik pairing of `a` and `b` (Mathlib `(Nat.unpair n).1`)",
    of1 phrase!"second component of the Szudzik unpairing of $v$" (.const unpairSnd) natDom
      "the `b` with `n` the Szudzik pairing of `a` and `b` (Mathlib `(Nat.unpair n).2`)",
    of2 phrase!"$v$-adic valuation of the integer $v$" (.const padicValZ) (some Numbers.prime) (some integer)
      "the exponent of the prime `p` in `n ≠ 0`, `0` at `0` (Mathlib `padicValInt`)",
    of2 phrase!"$v$-adic valuation of the rational number $v$" (.const padicValQ) (some Numbers.prime) (some rational)
      "`v_p(a) - v_p(b)` for `q = a/b`, `0` at `0` (Mathlib `padicValRat`)",
    of2 phrase!"$v$-adic norm of $v$" (.const padicNormQ) (some Numbers.prime) (some rational)
      "`p^{-v_p(q)}` of a rational number `q`, `0` at `0` (Mathlib `padicNorm`)",
    of1 phrase!"integer square root of $v$" (.const intSqrt) natDom
      "`⌊√n⌋`, the largest `r` with `r² ≤ n` (Mathlib `Int.sqrt`)",
    of2 phrase!"floor logarithm of $v$ to the base $v$" (close <| lamR fun x => lamR fun b => app2 (const intLog) b x)
      (some (predR fun x => lt (num 0) x)) baseDom
      "`⌊log_b x⌋` of a real number `x > 0`: the largest integer `k` with `b^k ≤ x` (Mathlib `Int.log b x`)",
    of2 phrase!"ceiling logarithm of $v$ to the base $v$" (close <| lamR fun x => lamR fun b => app2 (const intClog) b x)
      (some (predR fun x => lt (num 0) x)) baseDom
      "`⌈log_b x⌉` of a real number `x > 0`: the least integer `k` with `x ≤ b^k` (Mathlib `Int.clog b x`)",
    of2 phrase!"$v$th floor root of $v$" (.const floorRoot) posIntDom natDom
      "the largest `r` with `r^k ≤ n`, by the factorization of `n` (Mathlib `Nat.floorRoot k n`)",
    of2 phrase!"$v$th ceiling root of $v$" (.const ceilRoot) posIntDom natDom
      "the least `r` with `n ≤ r^k`, by the factorization of `n` (Mathlib `Nat.ceilRoot k n`)",
    of2 phrase!"part of $v$ prime to $v$" (.const divMaxPow) natDom natDom
      "`n` divided by the largest power of `p` that divides it (Mathlib `Nat.divMaxPow n p`)",
    of1 phrase!"index of the greatest Fibonacci number at most $v$" (.const greatestFib) natDom
      "the largest `k` with `F_k ≤ n` (Mathlib `Nat.greatestFib`)",
    of2 phrase!"bitwise and of $v$ and $v$" (.const bitAnd) (some integer) (some integer)
      "of two integers in two's complement (Mathlib `Int.land`)",
    of2 phrase!"bitwise or of $v$ and $v$" (.const bitOr) (some integer) (some integer)
      "of two integers in two's complement (Mathlib `Int.lor`)",
    of2 phrase!"bitwise exclusive or of $v$ and $v$" (.const bitXor) (some integer) (some integer)
      "of two integers in two's complement (Mathlib `Int.xor`)",
    of2 phrase!"bitwise difference of $v$ and $v$" (.const bitDiff) (some integer) (some integer)
      "the bits of `m` that are not bits of `n` (Mathlib `Int.ldiff`; `Nat.ldiff` on natural numbers)",
    of1 phrase!"bitwise complement of $v$" (.const bitNot) (some integer)
      "`-n - 1` (Mathlib `Int.lnot`)",
    of1 phrase!"rational square root of $v$" (.const ratSqrt) (some rational)
      "`⌊√a⌋/⌊√b⌋` of a rational number `a/b` in lowest terms: its square root when it is a square (Mathlib `Rat.sqrt`)",
    of2 phrase!"$v$th abscissa of the Pell sequence of $v$" (close <| lamR fun n => lamR fun a => app2 (const pellX) a n) natDom baseDom
      "`x_n` with `x_n + y_n √(a²-1) = (a + √(a²-1))^n`, for an integer `a ≥ 2` (Mathlib `Pell.xn`)",
    of2 phrase!"$v$th ordinate of the Pell sequence of $v$" (close <| lamR fun n => lamR fun a => app2 (const pellY) a n) natDom baseDom
      "`y_n` with `x_n + y_n √(a²-1) = (a + √(a²-1))^n`, for an integer `a ≥ 2` (Mathlib `Pell.yn`)",
    of1 phrase!"$v$th positive Bernoulli number" (.const bernoulliPos) natDom
      "the Bernoulli numbers with `B_1 = +1/2` (Mathlib `bernoulli'`)"]

end Leanify.Arithmetic
