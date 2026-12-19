import GapZeroMorphismImages.Article

namespace GapZeroMorphismImages.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,z,⟨h⟩,X,Y⟩
  apply (cancel_mono (imageFactorisationZero X Y).F.m).mp
  rw [IsImage.lift_fac, Category.id_comp]⟩

end GapZeroMorphismImages.Proofs
