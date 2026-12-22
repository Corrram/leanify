import GapPointedArrangements.Article

namespace GapPointedArrangements.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ D
  exact Finset.coe_singleton _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ D
  exact Finset.coe_singleton _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ D
  rfl⟩

end GapPointedArrangements.Proofs
