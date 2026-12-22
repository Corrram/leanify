import GapUnitActions.Article

namespace GapUnitActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ f
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ u D h x hx
  rw [h, hx]
  exact divp_self u⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ X _ x g y hy
  rw [hy]
  exact (Equiv.constSMulHom X g).symm_apply_apply x⟩

end GapUnitActions.Proofs
