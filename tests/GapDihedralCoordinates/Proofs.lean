import GapDihedralCoordinates.Article

namespace GapDihedralCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact congrArg (Sigma.mk D.1) (DihedralGroup.equivSum.symm_apply_apply D.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact congrArg (Sigma.mk D.1) ((DihedralGroup.oddCommuteEquiv D.1.property).symm_apply_apply D.2)⟩

end GapDihedralCoordinates.Proofs
