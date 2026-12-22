import GapReversedYonedaColimits.Article

namespace GapReversedYonedaColimits.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,D,F⟩
  exact (colimitCoyonedaHomIsoLimit D F).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,D,F⟩
  exact (colimitYonedaHomIsoLimitRightOp D F).inv_hom_id⟩

end GapReversedYonedaColimits.Proofs
