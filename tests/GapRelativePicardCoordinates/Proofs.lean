import GapRelativePicardCoordinates.Article

namespace GapRelativePicardCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,A,s,u,⟨h⟩,x⟩
  exact (Submodule.unitsQuotEquivRelPic R A).apply_symm_apply x⟩

end GapRelativePicardCoordinates.Proofs
