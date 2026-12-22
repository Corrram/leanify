import GapSemigroupChoices.Article

namespace GapSemigroupChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X m
  let _ := m
  exact mul_assoc⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X m a b
  let _ := m
  exact mul_comm a b⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X m
  let _ := m
  intro a b c h
  exact mul_left_cancel h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X m
  let _ := m
  intro a b c h
  exact mul_right_cancel h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X m
  let _ := m
  exact mul_assoc⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X m
  let _ := m
  exact add_assoc⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X m a b
  let _ := m
  exact add_comm a b⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro X m
  let _ := m
  intro a b c h
  exact add_left_cancel h⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro X m
  let _ := m
  intro a b c h
  exact add_right_cancel h⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro X m a b
  let _ := m
  exact mul_comm a b⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro X m a b
  let _ := m
  exact add_comm a b⟩

end GapSemigroupChoices.Proofs
