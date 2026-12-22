import GapArrowDiagramComparisons.Article

namespace GapArrowDiagramComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,G,a⟩
  exact (G.toStructuredArrowIsoToStructuredArrow a.pt F a.π.app (fun g => a.w g)).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,F,G,a⟩
  exact (G.toCostructuredArrowIsoToCostructuredArrow F a.pt a.ι.app (fun g => a.w g)).inv_hom_id⟩

end GapArrowDiagramComparisons.Proofs
