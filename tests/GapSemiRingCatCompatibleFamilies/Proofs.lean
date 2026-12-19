import GapSemiRingCatCompatibleFamilies.Article

namespace GapSemiRingCatCompatibleFamilies.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,F⟩
  exact (SemiRingCat.sectionsSubsemiring F).one_mem⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,j,F,i⟩
  exact map_one (SemiRingCat.limitπRingHom F i)⟩

end GapSemiRingCatCompatibleFamilies.Proofs
