import GapGradedChoices.Article

namespace GapGradedChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro I _ u
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro I _ m
  exact m.2.mul_assoc⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro I _ m
  exact m.2.mul_assoc⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro I _ m
  let _ := m.shift
  let _ := m.mon
  exact m.act.one_smul⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X _ m
  let _ := Classical.typeDecidableEq m.1
  exact m.2.2.left_inv.injective⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ X _ _ m
  let _ := Classical.typeDecidableEq m.1
  exact m.2.2.left_inv.injective⟩

end GapGradedChoices.Proofs
