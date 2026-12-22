import GapCongruenceNormalSubgroups.Article

namespace GapCongruenceNormalSubgroups.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ c
  exact QuotientGroup.con_subgroup c⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ c
  exact QuotientAddGroup.con_addSubgroup c⟩

end GapCongruenceNormalSubgroups.Proofs
