import GapTypeFunctorCoproductLegs.Article

namespace GapTypeFunctorCoproductLegs.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,G,a,x⟩
  exact (FunctorToTypes.binaryCoproductEquiv F G a).apply_symm_apply (Sum.inl x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,F,G,a,x⟩
  exact (FunctorToTypes.binaryCoproductEquiv F G a).apply_symm_apply (Sum.inr x)⟩

end GapTypeFunctorCoproductLegs.Proofs
