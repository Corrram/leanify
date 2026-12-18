import GapHeytingChoices.Article

namespace GapHeytingChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X m a
  let _ := m
  exact himp_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X m a
  let _ := m
  exact himp_self⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X m a
  let _ := m
  exact sdiff_self⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X m a
  let _ := m
  exact himp_self⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X m a
  let _ := m
  exact himp_self⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X m a
  let _ := m
  exact sdiff_self⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X m a
  let _ := m
  exact sdiff_self⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro X m
  let _ := m
  intro a
  exact ⟨bot_le, le_top⟩⟩

end GapHeytingChoices.Proofs
