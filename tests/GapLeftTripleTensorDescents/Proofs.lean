import GapLeftTripleTensorDescents.Article

namespace GapLeftTripleTensorDescents.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,X,Y,Z,⟨h⟩,⟨l⟩,⟨m'⟩,A,i,j,k,f⟩
  exact ι_mapBifunctor₁₂BifunctorDesc (F₁₂ := curriedTensor C) (G := curriedTensor C) (ρ₁₂ := ρ₁₂) (X₁ := X) (X₂ := Y) (X₃ := Z) (j := i+j+k) f i j k rfl⟩

end GapLeftTripleTensorDescents.Proofs
