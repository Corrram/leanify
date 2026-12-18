import GapMagmaChoices.Article

namespace GapMagmaChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X m a e rfl
  let _ := m
  exact mul_one a⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X m a e rfl
  let _ := m
  exact add_zero a⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X m a e rfl
  let _ := m
  exact mul_zero a⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro X m a e rfl
  let _ := m
  exact mul_zero a⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X m
  exact m.neg_zero⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X m
  exact m.inv_one⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro X m a e rfl
  let _ := m
  exact mul_one a⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro X m a e rfl
  let _ := m
  exact mul_one a⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  rintro X m a e rfl
  let _ := m
  exact add_zero a⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro X m a e rfl
  let _ := m
  exact add_zero a⟩

end GapMagmaChoices.Proofs
