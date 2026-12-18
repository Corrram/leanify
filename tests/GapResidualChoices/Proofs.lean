import GapResidualChoices.Article

namespace GapResidualChoices.Proofs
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
  exact sdiff_self⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X m a
  let _ := m
  exact sdiff_self⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X m a b
  let _ := m
  exact himp_self.trans himp_self.symm⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X m a
  exact ⟨a,rfl⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X m a
  exact ⟨a,rfl⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X m a b
  exact m.add_eq_sup a b⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro X m a b
  exact m.add_eq_sup a b⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro X m a b
  exact m.add_eq_sup a b⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro X m
  let _ := m
  exact kstar_idem⟩

end GapResidualChoices.Proofs
