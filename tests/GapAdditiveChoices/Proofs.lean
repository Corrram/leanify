import GapAdditiveChoices.Article

namespace GapAdditiveChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X m
  let _ := m
  exact add_assoc⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X m a b
  let _ := m
  exact add_comm a b⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X m a e rfl
  let _ := m
  exact add_zero a⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro X m a e rfl
  let _ := m
  exact add_zero a⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X m
  let _ := m
  exact add_assoc⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X m a b
  let _ := m
  exact add_comm a b⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro X m a e ⟨rfl,rfl⟩
  let _ := m
  exact add_zero 1⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro X m a e ⟨rfl,rfl⟩
  let _ := m
  exact add_zero 1⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  rintro X m a e ⟨rfl,rfl⟩
  let _ := m
  exact add_zero 1⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro X m a e ⟨rfl,rfl⟩
  let _ := m
  exact add_zero 1⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro X m
  let _ := m
  exact add_assoc⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11
  intro X m a b
  let _ := m
  exact add_comm a b⟩

end GapAdditiveChoices.Proofs
