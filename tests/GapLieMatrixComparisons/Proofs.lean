import GapLieMatrixComparisons.Article

namespace GapLieMatrixComparisons.Proofs
open Leanify.Types
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,N,f,d,P,h,x⟩
  exact (Matrix.lieConj P h).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,N,f,d,P,h,J,x⟩
  exact (skewAdjointMatricesLieSubalgebraEquiv J P h).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,N,f,d,i,x⟩
  exact (LieAlgebra.Orthogonal.typeBEquivSo' N R).symm_apply_apply x⟩

end GapLieMatrixComparisons.Proofs
