import GapCoproductPresentations.Article

namespace GapCoproductPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact congrArg (Sigma.mk D.1) ((PresentedGroup.coprodPresentations D.1.S D.1.T).symm_apply_apply D.2)⟩

end GapCoproductPresentations.Proofs
