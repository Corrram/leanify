import GapContinuantUpdates.Article

namespace GapContinuantUpdates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ D
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ D
  rfl⟩

end GapContinuantUpdates.Proofs
