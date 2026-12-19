import GapConjugatingCentralizerUnits.Article

namespace GapConjugatingCentralizerUnits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ D
  exact congrArg (Sigma.mk D.1) ((unitsCentralizerEquiv M D.1).symm_apply_apply D.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ D
  exact congrArg (Sigma.mk D.1) ((unitsCentralizerEquiv M D.1).apply_symm_apply D.2)⟩

end GapConjugatingCentralizerUnits.Proofs
