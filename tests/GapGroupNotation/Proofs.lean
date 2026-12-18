import GapGroupNotation.Article

namespace GapGroupNotation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X h
  exact h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X h
  exact h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X h
  exact h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X h
  exact h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X h
  exact h⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X h
  exact h⟩

end GapGroupNotation.Proofs
