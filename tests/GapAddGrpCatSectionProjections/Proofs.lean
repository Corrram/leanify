import GapAddGrpCatSectionProjections.Article

namespace GapAddGrpCatSectionProjections.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,F⟩
  exact (AddGrpCat.sectionsAddSubgroup F).zero_mem⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,j,F,k⟩
  exact map_zero (AddGrpCat.sectionsπAddMonoidHom F k)⟩

end GapAddGrpCatSectionProjections.Proofs
