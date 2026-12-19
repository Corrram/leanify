import GapIndCategoryComparisons.Article

namespace GapIndCategoryComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X⟩
  exact ((Ind.equivalence C).unitIso.app X).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,⟨h⟩⟩
  exact ((Ind.leftExactFunctorEquivalence C).unitIso.app X).hom_inv_id⟩

end GapIndCategoryComparisons.Proofs
