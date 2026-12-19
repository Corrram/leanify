import GapAdicFiniteFamilies.Article

namespace GapAdicFiniteFamilies.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,n,x⟩
  exact ⟨AdicCompletion.piEquivOfFintype_apply I (fun _ : Fin n => R) x, AdicCompletion.piEquivOfFintype_apply I (fun _ : Fin n => R) x⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,n,x⟩
  exact ⟨(AdicCompletion.sumEquivOfFintype I (fun _ : Fin n => R)).symm_apply_apply x,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,I,n,x⟩
  exact (AdicCompletion.ofTensorProductEquivOfPiFintype I (Fin n)).apply_symm_apply x⟩

end GapAdicFiniteFamilies.Proofs
