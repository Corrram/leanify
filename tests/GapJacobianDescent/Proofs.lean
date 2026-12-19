import GapJacobianDescent.Article

namespace GapJacobianDescent.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ P x h
  subst P
  let _ := x.1.2.1.property
  let _ := x.2.property
  exact Algebra.SubmersivePresentation.aeval_jacobianOfHasCoeffs x.1.2.2 x.2.val⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ P x h
  subst P
  let _ := x.1.2.1.property
  let _ := x.2.property
  exact Algebra.SubmersivePresentation.aeval_invJacobianOfHasCoeffs x.1.2.2 x.2.val⟩

end GapJacobianDescent.Proofs
