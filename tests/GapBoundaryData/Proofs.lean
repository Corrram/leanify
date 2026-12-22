import GapBoundaryData.Article

namespace GapBoundaryData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro s t rfl
  cases s <;> rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro n _ ⟨k,c⟩ _ s rfl
  simp⟩

end GapBoundaryData.Proofs
