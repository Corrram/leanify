import GapYonedaSectionComparisons.Article

namespace GapYonedaSectionComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,X,x⟩
  exact (compCoyonedaSectionsEquiv F X).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,F,X,x⟩
  exact (compYonedaSectionsEquiv F X).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,J,j,F,X,x⟩
  exact (opCompYonedaSectionsEquiv F X).symm_apply_apply x⟩

end GapYonedaSectionComparisons.Proofs
