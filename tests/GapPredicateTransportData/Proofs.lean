import GapPredicateTransportData.Article

namespace GapPredicateTransportData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X e
  exact (TransferPredicatePoint e).property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X e
  rfl⟩

end GapPredicateTransportData.Proofs
