import GapModuleSheafForgetfulComparisons.Article

namespace GapModuleSheafForgetfulComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R,M,N,f⟩
  exact (SheafOfModules.fullyFaithfulForget R).preimage_map f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,R,X,Y,h,k,e⟩
  exact (SheafOfModules.forgetToSheafModuleCatOfIso.{0,0,0,0} R X Y h k e).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,J,R⟩
  exact (SheafOfModules.toSheafCompSheafToPresheafIso.{0} R).hom_inv_id⟩

end GapModuleSheafForgetfulComparisons.Proofs
