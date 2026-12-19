import GapTransportedQuotients.Article

namespace GapTransportedQuotients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact QuotientTransportEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact QuotientCarrierEquiv.symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x
  exact QuotientRelationEquiv.symm_apply_apply x⟩

end GapTransportedQuotients.Proofs
