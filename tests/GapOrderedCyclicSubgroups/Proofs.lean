import GapOrderedCyclicSubgroups.Article

namespace GapOrderedCyclicSubgroups.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ _ _ x
  let _ := x.property.1
  let _ := x.property.2
  exact LinearOrderedCommGroup.Subgroup.genLTOne_lt_one x.val⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ _ _ x
  let _ := x.property.1
  let _ := x.property.2
  exact LinearOrderedAddCommGroup.Subgroup.negGen_neg x.val⟩

end GapOrderedCyclicSubgroups.Proofs
