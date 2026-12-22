import GapFormulaArity.Article

namespace GapFormulaArity.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, X, n, p, q⟩
  change ((FirstOrder.Language.BoundedFormula.sigmaImp ⟨n+1, p⟩ ⟨n+1, q⟩).1 : ℝ) = ((n+1 : ℕ) : ℝ)
  simp [FirstOrder.Language.BoundedFormula.sigmaImp]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, X, n, p, q⟩
  change (n : ℝ) + 1 = ((n+1 : ℕ) : ℝ)
  simp⟩

end GapFormulaArity.Proofs
