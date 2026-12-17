import GapRingChoices.Article

namespace GapRingChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X m
  let _ := m
  exact mul_add⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X m a e rfl
  let _ := m
  exact add_zero a⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X m a e rfl
  let _ := m
  exact mul_one a⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X m
  let _ := m
  exact mul_add⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro X m a e rfl
  let _ := m
  exact mul_one a⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro X m a e rfl
  let _ := m
  exact add_zero a⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro X m a e rfl
  let _ := m
  exact mul_one a⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro X m
  let _ := m
  exact mul_add⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro X m
  let _ := m
  exact mul_add⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro X m a e rfl
  let _ := m
  exact add_zero a⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  rintro X m a e rfl
  let _ := m
  exact mul_one a⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11
  rintro X m a e rfl
  let _ := m
  exact add_zero a⟩

end GapRingChoices.Proofs
