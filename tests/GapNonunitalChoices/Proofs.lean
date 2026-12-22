import GapNonunitalChoices.Article

namespace GapNonunitalChoices.Proofs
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
  intro X m a b
  let _ := m
  exact mul_comm a b⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X m a b
  let _ := m
  exact mul_comm a b⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X m
  let _ := m
  exact mul_add⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro X m a e rfl
  let _ := m
  exact add_zero a⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X m a b
  let _ := m
  exact mul_comm a b⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro X m a b
  let _ := m
  exact mul_comm a b⟩

end GapNonunitalChoices.Proofs
