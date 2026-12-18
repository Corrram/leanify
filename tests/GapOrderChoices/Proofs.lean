import GapOrderChoices.Article

namespace GapOrderChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X m
  let _ := m
  intro a b c hab hbc
  exact le_trans hab hbc⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X m a
  let _ := m
  exact ⟨a,le_refl a⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X m
  let _ := m
  intro a b c hab hbc
  exact le_trans hab hbc⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X m a
  let _ := m
  exact ⟨a,le_refl a⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X m a
  let _ := m
  exact ⟨a,le_refl a⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X m a
  let _ := m
  exact ⟨a,le_refl a⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X m a
  let _ := m
  exact ⟨a,le_refl a⟩⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro X m
  let _ := m
  intro a b c hab hbc
  exact le_trans hab hbc⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro X m a
  let _ := m
  exact ⟨a,le_refl a⟩⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro X m a
  let _ := m
  exact ⟨a,le_refl a⟩⟩

end GapOrderChoices.Proofs
