import Leanify.Library.Complex
import Leanify.Denote
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Topology.Connected.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.IntegerCompl
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-! # The meaning of the complex numbers

`Complex.model` interprets the base type of `Complex.vocab` as Mathlib's `ℂ` and its
constants as Mathlib's operations. -/

namespace Leanify.Complex

/-- `z^r` for a natural number `r` (Leanify asks that `r ∈ ℕ`). -/
noncomputable def powNat (z : ℂ) (r : ℝ) : ℂ := z ^ ⌊r⌋₊

/-- `∑_{k=a}^{b} f(k)` over the integers `k` with `a ≤ k ≤ b`. -/
noncomputable def finSum (a b : ℝ) (f : ℝ → ℂ) : ℂ :=
  Finset.sum (Finset.Icc ⌈a⌉ ⌊b⌋) fun k : ℤ => f k

/-- `∏_{k=a}^{b} f(k)` over the integers `k` with `a ≤ k ≤ b`. -/
noncomputable def finProd (a b : ℝ) (f : ℝ → ℂ) : ℂ :=
  Finset.prod (Finset.Icc ⌈a⌉ ⌊b⌋) fun k : ℤ => f k

/-! ### Functions of a complex variable -/

/-- An entire function: complex differentiable at every point (Mathlib `Differentiable ℂ`). -/
def Entire (f : ℂ → ℂ) : Prop := Differentiable ℂ f
/-- Holomorphic on `U`: complex differentiable at the points of `U` (Mathlib `DifferentiableOn ℂ`;
on an open set, at every point of it). -/
def HolomorphicOn (U : ℂ → Prop) (f : ℂ → ℂ) : Prop := DifferentiableOn ℂ f {z | U z}
/-- Bounded on `U`: `‖f(z)‖ ≤ M` there. -/
def BoundedOn (U : ℂ → Prop) (f : ℂ → ℂ) : Prop := ∃ M : ℝ, ∀ z, U z → ‖f z‖ ≤ M
/-- Constant on `U`. -/
def ConstantOn (U : ℂ → Prop) (f : ℂ → ℂ) : Prop := ∀ z w, U z → U w → f z = f w
/-- An open set of complex numbers (Mathlib `IsOpen`). -/
def OpenSet (U : ℂ → Prop) : Prop := IsOpen {z | U z}
/-- A connected set of complex numbers: nonempty and not the union of two disjoint relatively
open nonempty parts (Mathlib `IsConnected`). -/
def ConnectedSet (U : ℂ → Prop) : Prop := IsConnected {z | U z}

/-- `d` is the complex derivative of `f` at `z` (Mathlib `HasDerivAt`): `f'(z)` is the one
such `d`, defined where `f` is complex differentiable. -/
def HasDerivAtC (f : ℂ → ℂ) (d z : ℂ) : Prop := HasDerivAt f d z
/-- A polynomial function with complex coefficients: the evaluation of a polynomial of
`ℂ[X]` (Mathlib `Polynomial.eval`). -/
def PolyC (f : ℂ → ℂ) : Prop := ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z

/-! ### The Riemann zeta function -/

/-- The Riemann zeta function of a complex number (Mathlib `riemannZeta`, the analytic
continuation of `∑ n^{-s}`). Leanify asks that `s ≠ 1`, where it has a pole. -/
noncomputable def zeta (s : ℂ) : ℂ := riemannZeta s
/-- A nontrivial zero of the Riemann zeta function: a zero that is none of the trivial
zeros `-2, -4, …` (and is not `1`, where the function has a pole), as in Mathlib's
`RiemannHypothesis`. -/
def NontrivialZero (s : ℂ) : Prop := riemannZeta s = 0 ∧ (¬∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1

/-- The complex arctangent (Mathlib `Complex.arctan`); Leanify asks that `z ≠ ±i`. -/
noncomputable abbrev arctanC (z : ℂ) : ℂ := _root_.Complex.arctan z
/-- The completed Riemann zeta function `Λ(s)` (Mathlib `completedRiemannZeta`); Leanify asks
that `s ≠ 0, 1`, its poles. -/
noncomputable abbrev completedZeta (s : ℂ) : ℂ := completedRiemannZeta s
/-- Jacobi's theta function `θ(τ)` (Mathlib `jacobiTheta`); Leanify asks that `Im τ > 0`. -/
noncomputable abbrev jacobiThetaC (τ : ℂ) : ℂ := jacobiTheta τ
/-- The principal square root `z^{1/2}` (Mathlib `Complex.sqrt`). -/
noncomputable abbrev sqrtC (z : ℂ) : ℂ := _root_.Complex.sqrt z
/-- `z` is in the slit plane: `Re z > 0` or `Im z ≠ 0` (Mathlib `Complex.slitPlane`). -/
abbrev InSlitPlane (z : ℂ) : Prop := z ∈ _root_.Complex.slitPlane
/-- `z` is in the upper half-plane: `Im z > 0` (Mathlib `UpperHalfPlane.upperHalfPlaneSet`). -/
abbrev InUpperHalfPlane (z : ℂ) : Prop := z ∈ UpperHalfPlane.upperHalfPlaneSet
/-- Deligne's archimedean Gamma factor of a real place (Mathlib `Complex.Gammaℝ`). -/
noncomputable abbrev gammaRC (s : ℂ) : ℂ := _root_.Complex.Gammaℝ s
/-- Deligne's archimedean Gamma factor of a complex place (Mathlib `Complex.Gammaℂ`). -/
noncomputable abbrev gammaCC (s : ℂ) : ℂ := _root_.Complex.Gammaℂ s
/-- The digamma function `Γ'/Γ` (Mathlib `Complex.digamma`). -/
noncomputable abbrev digammaC (s : ℂ) : ℂ := _root_.Complex.digamma s
/-- The principal value of `z^w` (Mathlib `Complex.cpow`). -/
noncomputable abbrev cpowC (z w : ℂ) : ℂ := _root_.Complex.cpow z w
/-- The Jacobi theta function of two variables and its derivative (Mathlib `jacobiTheta₂`, `jacobiTheta₂'`). -/
noncomputable abbrev theta2C (z τ : ℂ) : ℂ := jacobiTheta₂ z τ
noncomputable abbrev theta2DerivC (z τ : ℂ) : ℂ := jacobiTheta₂' z τ
/-- The beta integral (Mathlib `Complex.betaIntegral`). -/
noncomputable abbrev betaIntegralC (u v : ℂ) : ℂ := _root_.Complex.betaIntegral u v
/-- The Gamma integral up to `X` (Mathlib `Complex.partialGamma`). -/
noncomputable abbrev partialGammaC (s : ℂ) (X : ℝ) : ℂ := _root_.Complex.partialGamma s X
/-- Not an integer (Mathlib `Complex.integerComplement`). -/
abbrev NotIntegerC (z : ℂ) : Prop := z ∈ _root_.Complex.integerComplement
/-- Gauss's hypergeometric function (Mathlib `ordinaryHypergeometric`). -/
noncomputable abbrev hypergeometricC (a b c z : ℂ) : ℂ := ordinaryHypergeometric a b c z

/-- Mathlib's `RiemannHypothesis` says that every nontrivial zero is on the critical line. -/
theorem riemannHypothesis_iff : RiemannHypothesis ↔ ∀ s, NontrivialZero s → s.re = 1 / 2 :=
  ⟨fun h s hs => h s hs.1 hs.2.1 hs.2.2, fun h s h0 hn h1 => h s ⟨h0, hn, h1⟩⟩

/-! The meanings of the constants, by name (`Complex.vocab.constLean`). -/
namespace Lean
def zero : ℂ := 0
abbrev ofReal (x : ℝ) : ℂ := x
abbrev add (z w : ℂ) : ℂ := z + w
abbrev sub (z w : ℂ) : ℂ := z - w
abbrev mul (z w : ℂ) : ℂ := z * w
noncomputable abbrev div (z w : ℂ) : ℂ := z / w
abbrev neg (z : ℂ) : ℂ := -z
noncomputable abbrev abs (z : ℂ) : ℝ := ‖z‖
abbrev conj (z : ℂ) : ℂ := (starRingEnd ℂ) z
abbrev re (z : ℂ) : ℝ := z.re
abbrev im (z : ℂ) : ℝ := z.im
end Lean

/-- The model of `Complex.vocab`, written out: its base type is `ℂ`. `#leanify_semantics`
builds the model of an article's vocabulary from the names in it (`Vocab.constLean`),
so an article does not have to name this one. -/
noncomputable def model : Model where
  base := fun _ => ℂ
  default := fun _ => 0
  consts := [
    ⟨.real ⟶ C, fun x : ℝ => (x : ℂ)⟩,
    ⟨C ⟶ C ⟶ C, fun z w : ℂ => z + w⟩,
    ⟨C ⟶ C ⟶ C, fun z w : ℂ => z - w⟩,
    ⟨C ⟶ C ⟶ C, fun z w : ℂ => z * w⟩,
    ⟨C ⟶ C ⟶ C, fun z w : ℂ => z / w⟩,
    ⟨C ⟶ C, fun z : ℂ => -z⟩,
    ⟨C ⟶ .real ⟶ C, powNat⟩,
    ⟨C ⟶ .real, fun z : ℂ => ‖z‖⟩,
    ⟨C ⟶ C, fun z : ℂ => (starRingEnd ℂ) z⟩,
    ⟨C ⟶ .real, fun z : ℂ => z.re⟩,
    ⟨C ⟶ .real, fun z : ℂ => z.im⟩,
    ⟨C ⟶ C, _root_.Complex.exp⟩,
    ⟨C, _root_.Complex.I⟩,
    ⟨.real ⟶ .real ⟶ (.real ⟶ C) ⟶ C, finSum⟩,
    ⟨.real ⟶ .real ⟶ (.real ⟶ C) ⟶ C, finProd⟩,
    ⟨(C ⟶ C) ⟶ .prop, Entire⟩,
    ⟨(C ⟶ .prop) ⟶ (C ⟶ C) ⟶ .prop, HolomorphicOn⟩,
    ⟨(C ⟶ .prop) ⟶ (C ⟶ C) ⟶ .prop, BoundedOn⟩,
    ⟨(C ⟶ .prop) ⟶ (C ⟶ C) ⟶ .prop, ConstantOn⟩,
    ⟨(C ⟶ .prop) ⟶ .prop, OpenSet⟩,
    ⟨(C ⟶ .prop) ⟶ .prop, ConnectedSet⟩,
    ⟨(C ⟶ C) ⟶ C ⟶ C ⟶ .prop, HasDerivAtC⟩,
    ⟨(C ⟶ C) ⟶ .prop, PolyC⟩,
    ⟨C ⟶ C, zeta⟩,
    ⟨C ⟶ .prop, NontrivialZero⟩,
    ⟨C ⟶ C, _root_.Complex.cos⟩,
    ⟨C ⟶ C, _root_.Complex.sin⟩,
    ⟨C ⟶ C, _root_.Complex.cosh⟩,
    ⟨C ⟶ C, _root_.Complex.sinh⟩,
    ⟨C ⟶ C, _root_.Complex.tanh⟩,
    ⟨C ⟶ C, _root_.Complex.tan⟩,
    ⟨C ⟶ .real, _root_.Complex.arg⟩,
    ⟨C ⟶ C, _root_.Complex.log⟩,
    ⟨C ⟶ C, _root_.Complex.cot⟩,
    ⟨C ⟶ C, arctanC⟩,
    ⟨C ⟶ C, completedZeta⟩,
    ⟨C ⟶ C, jacobiThetaC⟩,
    ⟨C ⟶ C, sqrtC⟩,
    ⟨C ⟶ .prop, InSlitPlane⟩,
    ⟨C ⟶ .prop, InUpperHalfPlane⟩,
    ⟨C ⟶ C, gammaRC⟩,
    ⟨C ⟶ C, gammaCC⟩,
    ⟨C ⟶ C, digammaC⟩,
    ⟨C ⟶ C ⟶ C, cpowC⟩,
    ⟨C ⟶ C ⟶ C, theta2C⟩,
    ⟨C ⟶ C ⟶ C, theta2DerivC⟩,
    ⟨C ⟶ C ⟶ C, betaIntegralC⟩,
    ⟨C ⟶ .real ⟶ C, partialGammaC⟩,
    ⟨C ⟶ .prop, NotIntegerC⟩,
    ⟨C ⟶ C ⟶ C ⟶ C ⟶ C, hypergeometricC⟩]

end Leanify.Complex
