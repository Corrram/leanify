import GapGrpCatSectionProjections.Article

namespace GapGrpCatSectionProjections.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,F⟩
  exact (GrpCat.sectionsSubgroup F).one_mem⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,j,F,k⟩
  exact map_one (GrpCat.sectionsπMonoidHom F k)⟩

end GapGrpCatSectionProjections.Proofs
