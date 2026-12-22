import GapStructuredConeComparisons.Article

namespace GapStructuredConeComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,a⟩
  exact (a.toStructuredArrowIsoToStructuredArrow).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,F,a⟩
  exact (a.toCostructuredArrowIsoToCostructuredArrow).inv_hom_id⟩

end GapStructuredConeComparisons.Proofs
