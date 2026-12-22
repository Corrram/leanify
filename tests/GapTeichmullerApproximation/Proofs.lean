import GapTeichmullerApproximation.Article

namespace GapTeichmullerApproximation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,p,⟨h⟩,⟨c⟩,⟨d⟩,x⟩
  exact (Perfection.quotientMulEquiv p I).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,p,⟨h⟩,⟨c⟩,⟨d⟩,x⟩
  exact Perfection.mk_teichmuller x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,I,p,⟨h⟩,⟨c⟩,⟨d⟩,x,n⟩
  rfl⟩

end GapTeichmullerApproximation.Proofs
