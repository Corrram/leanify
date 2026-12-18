import GapSmoothBijectionData.Article

namespace GapSmoothBijectionData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro a h
  exact h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro a
  rfl⟩

end GapSmoothBijectionData.Proofs
