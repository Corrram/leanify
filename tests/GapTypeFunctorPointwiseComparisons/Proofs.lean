import GapTypeFunctorPointwiseComparisons.Article

namespace GapTypeFunctorPointwiseComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,G,a,x⟩
  exact (FunctorToTypes.binaryProductEquiv F G a).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,F,G,a,x⟩
  exact (FunctorToTypes.binaryCoproductEquiv F G a).apply_symm_apply x⟩

end GapTypeFunctorPointwiseComparisons.Proofs
