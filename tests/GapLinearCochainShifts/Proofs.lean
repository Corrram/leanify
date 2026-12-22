import GapLinearCochainShifts.Article

namespace GapLinearCochainShifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,R,r,l,K,L,n,d,x⟩
  exact (Cochain.leftShiftLinearEquiv R K L n d (n+d) rfl).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,R,r,l,K,L,n,d,x⟩
  exact (Cochain.rightShiftLinearEquiv R K L n d (n-d) (sub_add_cancel n d)).symm_apply_apply x⟩

end GapLinearCochainShifts.Proofs
