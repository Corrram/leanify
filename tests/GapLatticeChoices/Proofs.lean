import GapLatticeChoices.Article

namespace GapLatticeChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X m a b
  let _ := m
  exact inf_comm a b⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X m a b
  let _ := m
  exact sup_comm a b⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X m a b
  let _ := m
  exact inf_comm a b⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X m a b
  let _ := m
  exact sup_comm a b⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X m
  let _ := m
  intro a
  exact inf_idem a⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X m a b
  let _ := m
  exact sup_comm a b⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X m a b
  let _ := m
  exact inf_comm a b⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro X m a b
  let _ := m
  exact sup_comm a b⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro X m
  let _ := m
  intro a
  exact sup_idem a⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro X m a b
  let _ := m
  exact inf_comm a b⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro X m
  let _ := m
  intro a
  exact sup_idem a⟩

end GapLatticeChoices.Proofs
