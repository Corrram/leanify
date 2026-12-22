import GapNormalCosetClasses.Article

namespace GapNormalCosetClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ D
  ext y
  exact QuotientGroup.leftRel_apply (s := D.1.val) (x := D.2) (y := y)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ D
  ext y
  exact QuotientAddGroup.leftRel_apply (s := D.1.val) (x := D.2) (y := y)⟩

end GapNormalCosetClasses.Proofs
