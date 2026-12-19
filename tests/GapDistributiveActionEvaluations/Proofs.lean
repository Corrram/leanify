import GapDistributiveActionEvaluations.Article

namespace GapDistributiveActionEvaluations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ M _ d
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ M _ d
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ M _ d
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ M _ d
  rfl⟩

end GapDistributiveActionEvaluations.Proofs
