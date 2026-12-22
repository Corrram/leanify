import GapRightTripleTensorDescents.Article

namespace GapRightTripleTensorDescents.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,X,Y,Z,⟨h⟩,⟨l⟩,⟨m'⟩,A,i,j,k,f⟩
  exact ι_mapBifunctorBifunctor₂₃Desc (F := curriedTensor C) (G₂₃ := curriedTensor C) (ρ₂₃ := ρ₂₃) (X₁ := X) (X₂ := Y) (X₃ := Z) (j := i+j+k) f i j k rfl⟩

end GapRightTripleTensorDescents.Proofs
