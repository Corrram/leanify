import GapHomotopyData.Article

namespace GapHomotopyData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ e
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro C _ _ K h rfl i j
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ e
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ _ e
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ _ e
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro C _ _ K h rfl i j
  rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro C _ _ e
  rfl⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro C _ _ e
  rfl⟩

end GapHomotopyData.Proofs
