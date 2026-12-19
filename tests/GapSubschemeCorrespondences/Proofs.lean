import GapSubschemeCorrespondences.Article

namespace GapSubschemeCorrespondences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact OpenRestrictionSectionsEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact IdealSubschemeArrowEquiv.symm_apply_apply x⟩

end GapSubschemeCorrespondences.Proofs
