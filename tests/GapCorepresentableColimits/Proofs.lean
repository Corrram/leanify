import GapCorepresentableColimits.Article

namespace GapCorepresentableColimits.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X⟩
  exact (Coyoneda.colimitCoyonedaIso X).hom_inv_id⟩

end GapCorepresentableColimits.Proofs
