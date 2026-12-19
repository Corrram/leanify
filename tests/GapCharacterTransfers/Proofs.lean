import GapCharacterTransfers.Article

namespace GapCharacterTransfers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ A _ x
  let _ := x.1.property
  intro g k
  change MonoidHom.transfer x.2 (g * k * g⁻¹ * k⁻¹) = 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm _ (MonoidHom.transfer x.2 k) _, mul_inv_cancel, one_mul, mul_inv_cancel]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ A _ x
  exact map_one x.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ A _ x
  let _ := x.1.property
  intro g k
  change AddMonoidHom.transfer x.2 (g + k + -g + -k) = 0
  rw [map_add, map_add, map_add, map_neg, map_neg, add_right_comm _ (AddMonoidHom.transfer x.2 k) _, add_neg_cancel, zero_add, add_neg_cancel]⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ A _ x
  exact map_zero x.2⟩

end GapCharacterTransfers.Proofs
