import GapGroupPresentationValues.Article

namespace GapGroupPresentationValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.1.g
  exact congrArg (Sigma.mk D.1) ((Group.Presentation.presentedGroupEquiv D.1.P).symm_apply_apply D.2)⟩

end GapGroupPresentationValues.Proofs
