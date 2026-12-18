import GapEmptyCarriersData.Article

namespace GapEmptyCarriersData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro b
  exact congrArg (Sigma.mk b.1) ((Equiv.equivEmptyEquiv b.1).symm_apply_apply b.2)⟩

end GapEmptyCarriersData.Proofs
