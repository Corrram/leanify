import GapPresentingStableSets.Article

namespace GapPresentingStableSets.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.a
  exact congrArg (Sigma.mk D) (Subtype.ext (SubMulAction.copy_eq _ D.C D.h))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.a
  exact congrArg (Sigma.mk D) (Subtype.ext (SubAddAction.copy_eq _ D.C D.h))⟩

end GapPresentingStableSets.Proofs
