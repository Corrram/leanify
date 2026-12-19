import GapPresentationDifferentials.Article

namespace GapPresentationDifferentials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ P x _
  let _ := x.1.2.1.property
  exact congrArg (Sigma.mk x.1) (x.1.2.2.aevalDifferentialEquiv.symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ P x _
  let _ := x.1.2.1.property
  exact Algebra.SubmersivePresentation.basisDeriv_apply x.1.2.2 x.2.1 x.2.2⟩

end GapPresentationDifferentials.Proofs
