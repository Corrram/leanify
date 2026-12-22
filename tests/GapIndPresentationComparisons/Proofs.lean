import GapIndPresentationComparisons.Article

namespace GapIndPresentationComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,A,⟨h⟩⟩
  exact IsColimit.desc_self _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X⟩
  exact (Ind.colimitPresentationCompYoneda X).hom_inv_id⟩

end GapIndPresentationComparisons.Proofs
