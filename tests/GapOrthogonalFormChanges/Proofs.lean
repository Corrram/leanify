import GapOrthogonalFormChanges.Article

namespace GapOrthogonalFormChanges.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ b x _
  let d := x.1
  exact congrArg (Sigma.mk d) ((LieAlgebra.Orthogonal.soIndefiniteEquiv (Fin d.1) (Fin d.2.1) R d.2.2.property).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ d
  exact LieAlgebra.Orthogonal.indefiniteDiagonal_transform (Fin d.1) (Fin d.2.1) R d.2.2.property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ _ x
  let _ := invertibleOfNonzero (two_ne_zero : (2:R) ≠ 0)
  exact congrArg (fun y => (⟨x.1,y⟩ : TypeDOrthogonalElement R)) ((LieAlgebra.Orthogonal.typeDEquivSo' (Fin x.1) R).symm_apply_apply x.2)⟩

end GapOrthogonalFormChanges.Proofs
