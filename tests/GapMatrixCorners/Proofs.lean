import GapMatrixCorners.Article

namespace GapMatrixCorners.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, n, i, M⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, n, i, M, v⟩
  exact (fromModuleCatToModuleCatLinearEquiv R M i).apply_symm_apply v⟩

end GapMatrixCorners.Proofs
