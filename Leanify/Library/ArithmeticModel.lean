import Leanify.Denote
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Computability.Ackermann
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.MaxPrimeFac
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.NthRoot.Defs
import Mathlib.Data.Int.GCD
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.CarmichaelNumber
import Mathlib.NumberTheory.AlmostPrime
import Mathlib.NumberTheory.FermatPsp
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.Data.Nat.Hyperoperation
import Mathlib.Data.Nat.Pairing
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Data.Nat.Size
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.Int.Log
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Rat.Sqrt
import Mathlib.NumberTheory.PellMatiyasevic
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.SmoothNumbers

/-! # The meaning of the field `arithmetic`

The arithmetic functions of Mathlib as functions of real numbers: each takes the integer
part of its arguments (Leanify asks that they be positive integers, or primes, where the
function is meant). -/

namespace Leanify.Arithmetic

/-- Euler's totient function. -/
noncomputable def totient (n : ℝ) : ℝ := (Nat.totient ⌊n⌋₊ : ℝ)

/-- The Möbius function. -/
noncomputable def moebius (n : ℝ) : ℝ := (ArithmeticFunction.moebius ⌊n⌋₊ : ℝ)

/-- The number of positive divisors. -/
noncomputable def numDivisors (n : ℝ) : ℝ := ((Nat.divisors ⌊n⌋₊).card : ℝ)

/-- `σ_k(n)`, the sum of the `k`-th powers of the divisors of `n`. -/
noncomputable def sigma (k n : ℝ) : ℝ := (ArithmeticFunction.sigma ⌊k⌋₊ ⌊n⌋₊ : ℝ)

/-- `π(x)`, the number of primes `p ≤ x`. -/
noncomputable def primeCounting (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)

/-- The `n`-th prime, `p_1 = 2`. -/
noncomputable def nthPrime (n : ℝ) : ℝ := (Nat.nth Nat.Prime (⌊n⌋₊ - 1) : ℝ)

/-- `ω(n)`, the number of distinct prime factors. -/
noncomputable def omega (n : ℝ) : ℝ := (ArithmeticFunction.cardDistinctFactors ⌊n⌋₊ : ℝ)

/-- `Ω(n)`, the number of prime factors counted with multiplicity. -/
noncomputable def bigOmega (n : ℝ) : ℝ := (ArithmeticFunction.cardFactors ⌊n⌋₊ : ℝ)

/-- The exponent of the prime `p` in `n`. -/
noncomputable def padicVal (p n : ℝ) : ℝ := (padicValNat ⌊p⌋₊ ⌊n⌋₊ : ℝ)

/-- The multiplicative order of the integer `a` modulo `n`. -/
noncomputable def orderMod (a n : ℝ) : ℝ := (orderOf (((⌊a⌋ : ℤ) : ZMod ⌊n⌋₊)) : ℝ)

/-- The sum of the digits of `n` in base `b`. -/
noncomputable def digitSum (b n : ℝ) : ℝ := ((Nat.digits ⌊b⌋₊ ⌊n⌋₊).sum : ℝ)

/-- The primorial: the product of the primes up to `n`. -/
noncomputable def primorial (n : ℝ) : ℝ := (_root_.primorial ⌊n⌋₊ : ℝ)

/-- The Jacobi symbol of `a` over `n`. -/
noncomputable def jacobi (a n : ℝ) : ℝ := (jacobiSym ⌊a⌋ ⌊n⌋₊ : ℝ)

/-- The Ackermann function of two natural numbers. -/
noncomputable def ack (m n : ℝ) : ℝ := (_root_.ack ⌊m⌋₊ ⌊n⌋₊ : ℝ)

/-- The integer logarithm `⌊log_b n⌋`: the largest `k` with `b^k ≤ n` (Mathlib `Nat.log`). -/
noncomputable def natLog (b n : ℝ) : ℝ := (Nat.log ⌊b⌋₊ ⌊n⌋₊ : ℝ)

/-- The upper integer logarithm `⌈log_b n⌉`: the least `k` with `n ≤ b^k` (Mathlib `Nat.clog`). -/
noncomputable def natClog (b n : ℝ) : ℝ := (Nat.clog ⌊b⌋₊ ⌊n⌋₊ : ℝ)

/-- The number of primes less than `n` (Mathlib `Nat.primeCounting'`). -/
noncomputable def primeCountingLt (n : ℝ) : ℝ := (Nat.primeCounting' ⌊n⌋₊ : ℝ)

/-- The sum of the proper divisors of `n` (Mathlib `Nat.properDivisors`). -/
noncomputable def properDivisorSum (n : ℝ) : ℝ := ((∑ d ∈ Nat.properDivisors ⌊n⌋₊, d : ℕ) : ℝ)

/-- The number of proper divisors of `n` (Mathlib `Nat.properDivisors`). -/
noncomputable def numProperDivisors (n : ℝ) : ℝ := ((Nat.properDivisors ⌊n⌋₊).card : ℝ)

/-- The largest prime factor of `n` (Mathlib `Nat.maxPrimeFac`). -/
noncomputable def maxPrimeFac (n : ℝ) : ℝ := (Nat.maxPrimeFac ⌊n⌋₊ : ℝ)

/-- The least common multiple of `1, …, n` (Mathlib `Nat.lcmUpto`). -/
noncomputable def lcmUpto (n : ℝ) : ℝ := (Nat.lcmUpto ⌊n⌋₊ : ℝ)

/-- The integer `k`-th root `⌊n^{1/k}⌋` (Mathlib `Nat.nthRoot`). -/
noncomputable def nthRoot (k n : ℝ) : ℝ := (Nat.nthRoot ⌊k⌋₊ ⌊n⌋₊ : ℝ)

/-- The first Bézout coefficient of `a` and `b` (Mathlib `Nat.gcdA`). -/
noncomputable def gcdA (a b : ℝ) : ℝ := (Nat.gcdA ⌊a⌋₊ ⌊b⌋₊ : ℝ)

/-- The second Bézout coefficient of `a` and `b` (Mathlib `Nat.gcdB`). -/
noncomputable def gcdB (a b : ℝ) : ℝ := (Nat.gcdB ⌊a⌋₊ ⌊b⌋₊ : ℝ)

/-- The abundancy index `σ(n)/n` (Mathlib `Nat.abundancyIndex`). -/
noncomputable def abundancyIndex (n : ℝ) : ℝ := ((Nat.abundancyIndex ⌊n⌋₊ : ℚ) : ℝ)

/-- `n` is a Carmichael number (Mathlib `Nat.IsCarmichael`). -/
def IsCarmichaelNumber (n : ℝ) : Prop := Nat.IsCarmichael ⌊n⌋₊

/-- `n` is a semiprime (Mathlib `Nat.IsSemiprime`). -/
def IsSemiprimeNumber (n : ℝ) : Prop := Nat.IsSemiprime ⌊n⌋₊

/-- `n` is a weird number (Mathlib `Nat.Weird`). -/
def IsWeirdNumber (n : ℝ) : Prop := Nat.Weird ⌊n⌋₊

/-- `n` is pseudoperfect (Mathlib `Nat.Pseudoperfect`). -/
def IsPseudoperfectNumber (n : ℝ) : Prop := Nat.Pseudoperfect ⌊n⌋₊

/-- `n` is a Fermat pseudoprime to base `b` (Mathlib `Nat.FermatPsp`). -/
def IsFermatPseudoprime (n b : ℝ) : Prop := Nat.FermatPsp ⌊n⌋₊ ⌊b⌋₊

/-- `n` is a probable prime to base `b` (Mathlib `Nat.ProbablePrime`). -/
def IsProbablePrimeTo (n b : ℝ) : Prop := Nat.ProbablePrime ⌊n⌋₊ ⌊b⌋₊

/-- `n` has exactly `k` prime factors counted with multiplicity (Mathlib `Nat.IsAlmostPrime`). -/
def IsAlmostPrimeOf (k n : ℝ) : Prop := Nat.IsAlmostPrime ⌊k⌋₊ ⌊n⌋₊

/-- `D` is a fundamental discriminant (Mathlib `Int.IsFundamentalDiscr`). -/
def IsFundamentalDiscriminant (d : ℝ) : Prop := Int.IsFundamentalDiscr ⌊d⌋

/-- The `n`-th hyperoperation of `m` and `k` (Mathlib `hyperoperation`). -/
noncomputable def hyperop (n m k : ℝ) : ℝ := (hyperoperation ⌊n⌋₊ ⌊m⌋₊ ⌊k⌋₊ : ℝ)

/-- Szudzik's pairing of two natural numbers (Mathlib `Nat.pair`). -/
noncomputable def pair (a b : ℝ) : ℝ := (Nat.pair ⌊a⌋₊ ⌊b⌋₊ : ℝ)

/-- The `i`-th term of the Lucas–Lehmer sequence `4, 14, 194, …` (Mathlib `LucasLehmer.s`). -/
noncomputable def lucasLehmer (i : ℝ) : ℝ := (LucasLehmer.s ⌊i⌋₊ : ℝ)

/-- The number of binary digits of `n` (Mathlib `Nat.size`). -/
noncomputable def bitLength (n : ℝ) : ℝ := (Nat.size ⌊n⌋₊ : ℝ)

/-- The first component of Szudzik's unpairing of `n` (Mathlib `Nat.unpair`). -/
noncomputable def unpairFst (n : ℝ) : ℝ := ((Nat.unpair ⌊n⌋₊).1 : ℝ)

/-- The second component of Szudzik's unpairing of `n` (Mathlib `Nat.unpair`). -/
noncomputable def unpairSnd (n : ℝ) : ℝ := ((Nat.unpair ⌊n⌋₊).2 : ℝ)

/-- A real number as a rational number: the rational `q` with `(q : ℝ) = x`, `0` if there is
none (Leanify asks that `x` be rational where it is used). -/
noncomputable def toRat (x : ℝ) : ℚ :=
  haveI := Classical.propDecidable (∃ q : ℚ, (q : ℝ) = x)
  if h : ∃ q : ℚ, (q : ℝ) = x then h.choose else 0

/-- A rational number read as a real number is itself. -/
theorem toRat_cast (q : ℚ) : toRat q = q := by
  unfold toRat
  split
  · next h => exact_mod_cast h.choose_spec
  · next h => exact absurd ⟨q, rfl⟩ h

/-- The `p`-adic valuation of an integer (Mathlib `padicValInt`). -/
noncomputable def padicValZ (p z : ℝ) : ℝ := (padicValInt ⌊p⌋₊ ⌊z⌋ : ℝ)

/-- The `p`-adic valuation of a rational number (Mathlib `padicValRat`). -/
noncomputable def padicValQ (p x : ℝ) : ℝ := (padicValRat ⌊p⌋₊ (toRat x) : ℝ)

/-- The `p`-adic norm of a rational number (Mathlib `padicNorm`). -/
noncomputable def padicNormQ (p x : ℝ) : ℝ := (padicNorm ⌊p⌋₊ (toRat x) : ℝ)

/-- The integer square root `⌊√n⌋` (Mathlib `Int.sqrt`). -/
noncomputable def intSqrt (n : ℝ) : ℝ := (Int.sqrt ⌊n⌋ : ℝ)

/-- `⌊log_b x⌋` of a real number (Mathlib `Int.log`). -/
noncomputable def intLog (b x : ℝ) : ℝ := (Int.log ⌊b⌋₊ x : ℝ)

/-- `⌈log_b x⌉` of a real number (Mathlib `Int.clog`). -/
noncomputable def intClog (b x : ℝ) : ℝ := (Int.clog ⌊b⌋₊ x : ℝ)

/-- The floor root by the factorization (Mathlib `Nat.floorRoot`). -/
noncomputable def floorRoot (k n : ℝ) : ℝ := (Nat.floorRoot ⌊k⌋₊ ⌊n⌋₊ : ℝ)
/-- The ceiling root by the factorization (Mathlib `Nat.ceilRoot`). -/
noncomputable def ceilRoot (k n : ℝ) : ℝ := (Nat.ceilRoot ⌊k⌋₊ ⌊n⌋₊ : ℝ)
/-- `n` divided by the largest power of `p` dividing it (Mathlib `Nat.divMaxPow`). -/
noncomputable def divMaxPow (n p : ℝ) : ℝ := (Nat.divMaxPow ⌊n⌋₊ ⌊p⌋₊ : ℝ)
/-- The largest `k` with `fib k ≤ n` (Mathlib `Nat.greatestFib`). -/
noncomputable def greatestFib (n : ℝ) : ℝ := (Nat.greatestFib ⌊n⌋₊ : ℝ)
/-- Bitwise operations of integers (Mathlib `Int.land`, `Int.lor`, `Int.xor`, `Int.ldiff`, `Int.lnot`). -/
noncomputable def bitAnd (a b : ℝ) : ℝ := (Int.land ⌊a⌋ ⌊b⌋ : ℝ)
noncomputable def bitOr (a b : ℝ) : ℝ := (Int.lor ⌊a⌋ ⌊b⌋ : ℝ)
noncomputable def bitXor (a b : ℝ) : ℝ := (Int.xor ⌊a⌋ ⌊b⌋ : ℝ)
noncomputable def bitDiff (a b : ℝ) : ℝ := (Int.ldiff ⌊a⌋ ⌊b⌋ : ℝ)
noncomputable def bitNot (a : ℝ) : ℝ := (Int.lnot ⌊a⌋ : ℝ)
/-- The square root of a rational number by its numerator and denominator (Mathlib `Rat.sqrt`). -/
noncomputable def ratSqrt (x : ℝ) : ℝ := (Rat.sqrt (toRat x) : ℝ)
/-- `n` is nonzero with at most `k` prime factors (Mathlib `Nat.IsAtMostAlmostPrime`). -/
def IsAtMostAlmostPrimeOf (k n : ℝ) : Prop := Nat.IsAtMostAlmostPrime ⌊k⌋₊ ⌊n⌋₊
/-- The solutions of Pell's equation `x² - (a² - 1) y² = 1` (Mathlib `Pell.xn`, `Pell.yn`), `0` for `a < 2`. -/
noncomputable def pellX (a n : ℝ) : ℝ :=
  haveI := Classical.propDecidable (1 < ⌊a⌋₊)
  if h : 1 < ⌊a⌋₊ then (Pell.xn h ⌊n⌋₊ : ℝ) else 0
noncomputable def pellY (a n : ℝ) : ℝ :=
  haveI := Classical.propDecidable (1 < ⌊a⌋₊)
  if h : 1 < ⌊a⌋₊ then (Pell.yn h ⌊n⌋₊ : ℝ) else 0
/-- The Bernoulli numbers with `B₁ = 1/2` (Mathlib `bernoulli'`). -/
noncomputable def bernoulliPos (n : ℝ) : ℝ := (bernoulli' ⌊n⌋₊ : ℝ)
/-- `n` is nonzero and its prime factors are less than `k` (Mathlib `Nat.smoothNumbers`). -/
def IsSmoothBelow (k n : ℝ) : Prop := ⌊n⌋₊ ∈ Nat.smoothNumbers ⌊k⌋₊

end Leanify.Arithmetic
