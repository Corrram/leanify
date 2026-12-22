import GapAdjoiningIdentities.Article

namespace GapAdjoiningIdentities.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ d
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ d
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ d
  rcases d with ⟨e, y⟩; cases y <;> rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro M _ d
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro M _ d
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro M _ d
  rcases d with ⟨e, y⟩; cases y <;> rfl⟩

end GapAdjoiningIdentities.Proofs
