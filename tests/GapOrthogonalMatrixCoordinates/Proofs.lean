import GapOrthogonalMatrixCoordinates.Article

namespace GapOrthogonalMatrixCoordinates.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨h⟩,R,r,l,I,s,A,B,⟨m⟩,⟨n⟩,f,g,⟨o⟩,x⟩
  exact (HomOrthogonal.matrixDecompositionLinearEquiv (R := R) (f := f) (g := g) o).symm_apply_apply x⟩

end GapOrthogonalMatrixCoordinates.Proofs
