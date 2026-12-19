import GapGradedTensorComparisons.Article

namespace GapGradedTensorComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,X,Y,⟨z⟩,e,g⟩
  exact (GradedObject.Monoidal.tensorIso e g).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,X,Y,⟨z⟩,A,i,j,f⟩
  exact ι_tensorObjDesc (X₁ := X) (X₂ := Y) f i j rfl⟩

end GapGradedTensorComparisons.Proofs
