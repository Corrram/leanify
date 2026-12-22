import GapJacobianWitnesses.Article

namespace GapJacobianWitnesses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ x
  let _ := x.2.1.property
  exact x.2.2.toPresentation.finite_coeffs⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ x
  let _ := x.2.1.property
  exact x.2.2.finite_coeffs⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ A _ _ P x _
  let _ := x.1.2.1.property
  let _ := x.2.1.property
  exact congrArg (fun y => (⟨x.1,y⟩ : DescentWitnessPolynomial R A)) (x.1.2.2.map_jacobianRelationsOfHasCoeffs x.2.1.val x.2.2)⟩

end GapJacobianWitnesses.Proofs
