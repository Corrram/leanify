import GapProfiniteKanSections.Article

namespace GapProfiniteKanSections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact LightCondensedLanSectionsEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact LightCondensedLanNaturalEquiv.symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x
  exact CondensedLanSectionsEquiv.symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro x
  exact CondensedLanNaturalEquiv.symm_apply_apply x⟩

end GapProfiniteKanSections.Proofs
