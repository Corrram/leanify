import GapCommaSubobjectComparisons.Article

namespace GapCommaSubobjectComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,X,A,⟨h⟩,⟨k⟩,x⟩
  exact ((StructuredArrow.subobjectEquiv A).toEquiv).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,F,X,A,⟨h⟩,⟨k⟩,x⟩
  exact ((CostructuredArrow.quotientEquiv A).toEquiv).symm_apply_apply x⟩

end GapCommaSubobjectComparisons.Proofs
