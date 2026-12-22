import GapArrowHomotopyDifferences.Article

namespace GapArrowHomotopyDifferences.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,U,V,f,g,x⟩
  exact (Arrow.LeftHomotopy.equivSubZero (f := f) (g := g)).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,U,V,f,g,x⟩
  exact (Arrow.RightHomotopy.equivSubZero (f := f) (g := g)).symm_apply_apply x⟩

end GapArrowHomotopyDifferences.Proofs
