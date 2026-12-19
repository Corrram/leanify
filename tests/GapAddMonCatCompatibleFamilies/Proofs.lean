import GapAddMonCatCompatibleFamilies.Article

namespace GapAddMonCatCompatibleFamilies.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,F⟩
  exact (AddMonCat.sectionsAddSubmonoid F).zero_mem⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,j,F,i⟩
  exact map_zero (AddMonCat.limitπAddMonoidHom F i)⟩

end GapAddMonCatCompatibleFamilies.Proofs
