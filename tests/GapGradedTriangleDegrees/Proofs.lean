import GapGradedTriangleDegrees.Article

namespace GapGradedTriangleDegrees.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I,a,i,j,k⟩
  exact (triangleIndexData I).hp₂₃ (i,j,k)⟩

end GapGradedTriangleDegrees.Proofs
