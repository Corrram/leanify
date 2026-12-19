import GapModuleSheafIdentityComparisons.Article

namespace GapModuleSheafIdentityComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R⟩
  exact (SheafOfModules.pushforwardId.{0} R).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,R⟩
  exact (SheafOfModules.pullbackId.{0} R).hom_inv_id⟩

end GapModuleSheafIdentityComparisons.Proofs
