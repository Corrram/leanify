import GapOverYonedaColimits.Article

namespace GapOverYonedaColimits.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,G,H⟩
  exact (IndizationClosedUnderFilteredColimitsAux.compYonedaColimitIsoColimitCompYoneda F G H).hom_inv_id⟩

end GapOverYonedaColimits.Proofs
