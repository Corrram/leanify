import Leanify.Denote
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # The meaning of the field `calculus`

Higher derivatives of a real function, for a natural number given as a real number. -/

namespace Leanify.Calculus

/-- The `⌊n⌋₊`th derivative of `f` (Mathlib `iteratedDeriv`). -/
noncomputable def nthDeriv (n : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := iteratedDeriv ⌊n⌋₊ f

/-- `f` is `⌊n⌋₊` times continuously differentiable (Mathlib `ContDiff ℝ n`). -/
def TimesContDiff (n : ℝ) (f : ℝ → ℝ) : Prop := ContDiff ℝ ⌊n⌋₊ f

/-- `f` is `⌊n⌋₊` times differentiable: its derivatives of order `k < ⌊n⌋₊` are
differentiable. -/
def TimesDiff (n : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, k < ⌊n⌋₊ → Differentiable ℝ (iteratedDeriv k f)

/-- `f` is of class `C^⌊n⌋₊` on a set (Mathlib `ContDiffOn ℝ n`). -/
def TimesContDiffOn (n : ℝ) (A : ℝ → Prop) (f : ℝ → ℝ) : Prop := ContDiffOn ℝ ⌊n⌋₊ f {x | A x}

/-- The `⌊n⌋₊`th derivative of `f` within a set (Mathlib `iteratedDerivWithin`). -/
noncomputable def nthDerivOn (n : ℝ) (f : ℝ → ℝ) (A : ℝ → Prop) : ℝ → ℝ :=
  iteratedDerivWithin ⌊n⌋₊ f {x | A x}

end Leanify.Calculus
