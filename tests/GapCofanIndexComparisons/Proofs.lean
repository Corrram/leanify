import GapCofanIndexComparisons.Article

namespace GapCofanIndexComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,I,F,t,e,x⟩
  exact (Cofan.isColimitEquivOfEquiv e t).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,I,F,t,G,x⟩
  exact (Cofan.isColimitMapCoconeEquiv G F t).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,I,F,t,h,s⟩
  rfl⟩

end GapCofanIndexComparisons.Proofs
