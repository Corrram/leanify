import Leanify.Denote
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Basic.Real.ConjExponents
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Sign

/-! # The meaning of the field `special`

The beta function, the zeta function on `(1, ∞)` and the Bernoulli numbers as real functions
(Leanify asks for positive arguments, `s > 1` and natural numbers, where they are used). -/

namespace Leanify.Special

/-- `B(x,y) = Γ(x)Γ(y)/Γ(x+y)`. -/
noncomputable def beta (x y : ℝ) : ℝ := Real.Gamma x * Real.Gamma y / Real.Gamma (x + y)

/-- `ζ(s) = ∑_{n ≥ 1} n^{-s}` (for `s > 1`; it equals `riemannZeta s` there). -/
noncomputable def zeta (s : ℝ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s

/-- The `n`-th Bernoulli number, `B_1 = -1/2`. -/
noncomputable def bernoulli (n : ℝ) : ℝ := (_root_.bernoulli ⌊n⌋₊ : ℝ)

/-- The logarithm of `x` to the base `b` (Mathlib's `Real.logb b x`). -/
noncomputable abbrev logTo (x b : ℝ) : ℝ := Real.logb b x

/-- The conjugate of the golden ratio, `(1 - √5)/2` (Mathlib's `Real.goldenConj`). -/
noncomputable abbrev goldenConj : ℝ := Real.goldenConj

/-- The positive part of the logarithm, `max 0 (log x)` (Mathlib's `Real.posLog`). -/
noncomputable abbrev posLog (x : ℝ) : ℝ := Real.posLog x

/-- The `k`-th Bernoulli polynomial at `x` (Mathlib's `bernoulliFun`). -/
noncomputable def bernoulliFun (k x : ℝ) : ℝ := _root_.bernoulliFun ⌊k⌋₊ x

/-- A smooth function from `0` to `1` on `[0, 1]` (Mathlib's `Real.smoothTransition`). -/
noncomputable abbrev smoothTransition (x : ℝ) : ℝ := Real.smoothTransition x

/-- `p` and `q` are Hölder conjugate (Mathlib's `Real.HolderConjugate`). -/
abbrev IsHolderConjugate (p q : ℝ) : Prop := Real.HolderConjugate p q

/-- `x` is a Liouville number with exponent `p` (Mathlib's `LiouvilleWith`). -/
abbrev IsLiouvilleWith (p x : ℝ) : Prop := LiouvilleWith p x

/-- The `n`-th term `n!/(√(2n) (n/e)^n)` of Stirling's sequence (Mathlib's `Stirling.stirlingSeq`). -/
noncomputable def stirlingSeq (n : ℝ) : ℝ := Stirling.stirlingSeq ⌊n⌋₊

/-- The `k`-th partial product of Wallis' product for `π/2` (Mathlib's `Real.Wallis.W`). -/
noncomputable def wallis (k : ℝ) : ℝ := Real.Wallis.W ⌊k⌋₊

/-- The sign of a real number (Mathlib's `Real.sign`). -/
noncomputable abbrev sign (x : ℝ) : ℝ := Real.sign x
/-- `exp(-1/x)` for `x > 0`, `0` otherwise (Mathlib `expNegInvGlue`). -/
noncomputable abbrev expNegInvGlue (x : ℝ) : ℝ := _root_.expNegInvGlue x
/-- Nested square roots of two (Mathlib `Real.sqrtTwoAddSeries`). -/
noncomputable def sqrtTwoAddSeries (x n : ℝ) : ℝ := Real.sqrtTwoAddSeries x ⌊n⌋₊

end Leanify.Special
