import GapTotalComplexSymmetries.Article

namespace GapTotalComplexSymmetries.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I, c, t, b, ⟨h⟩, i, j⟩
  exact h.σ_symm i j⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I, c, t, b, k, p⟩
  exact (ComplexShape.symmetryEquiv c c c k).symm_apply_apply p⟩

end GapTotalComplexSymmetries.Proofs
