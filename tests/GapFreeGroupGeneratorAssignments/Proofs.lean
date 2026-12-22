import GapFreeGroupGeneratorAssignments.Article

namespace GapFreeGroupGeneratorAssignments.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ _ d
  exact IsFreeGroup.lift_of d.1 d.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ _ d
  exact IsFreeGroup.lift_of d.1 d.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ _ d
  exact IsFreeAddGroup.lift_of d.1 d.2⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ _ d
  exact IsFreeAddGroup.lift_of d.1 d.2⟩

end GapFreeGroupGeneratorAssignments.Proofs
