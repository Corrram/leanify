import GapCoalgebraForgetfulUnits.Article

namespace GapCoalgebraForgetfulUnits.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r⟩
  exact ((BialgCat.MonoidalCategory.inducingFunctorData R).εIso).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r⟩
  exact ((CoalgCat.MonoidalCategory.inducingFunctorData R).εIso).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r⟩
  exact ((HopfAlgCat.MonoidalCategory.inducingFunctorData R).εIso).hom_inv_id⟩

end GapCoalgebraForgetfulUnits.Proofs
