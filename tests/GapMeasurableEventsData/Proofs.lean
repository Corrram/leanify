import GapMeasurableEventsData.Article

namespace GapMeasurableEventsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, s, h⟩
  simp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X
  rfl⟩

end GapMeasurableEventsData.Proofs
