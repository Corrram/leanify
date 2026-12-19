import GapAdjoinedIdentityRetractions.Article

namespace GapAdjoinedIdentityRetractions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ d
  rcases d with ⟨x, y⟩; cases y <;> rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ d
  rcases d with ⟨x, y⟩; cases y
  · exact (mul_one x).symm
  · rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ d
  rcases d with ⟨x, y⟩; cases y <;> rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro M _ d
  rcases d with ⟨x, y⟩; cases y
  · exact (add_zero x).symm
  · rfl⟩

end GapAdjoinedIdentityRetractions.Proofs
