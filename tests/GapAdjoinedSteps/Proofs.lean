import GapAdjoinedSteps.Article

namespace GapAdjoinedSteps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C
  rfl⟩

end GapAdjoinedSteps.Proofs
