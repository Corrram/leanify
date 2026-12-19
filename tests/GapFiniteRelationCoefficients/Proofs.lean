import GapFiniteRelationCoefficients.Article

namespace GapFiniteRelationCoefficients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  exact Finset.finite_toSet _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ B
  let _ := B.property
  exact (Algebra.SubmersivePresentation.ofSubsingleton.{0,0,0,0} R B.val).toPresentation.finite_coeffs⟩

end GapFiniteRelationCoefficients.Proofs
