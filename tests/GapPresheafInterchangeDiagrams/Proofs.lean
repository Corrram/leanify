import GapPresheafInterchangeDiagrams.Article

namespace GapPresheafInterchangeDiagrams.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,A,K,⟨h⟩⟩
  exact (PreservesFiniteLimitsOfIsFilteredCostructuredArrowYonedaAux.functorToInterchangeIso A K).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,A,K,⟨h⟩⟩
  exact (PreservesFiniteLimitsOfIsFilteredCostructuredArrowYonedaAux.flipFunctorToInterchange A K).inv_hom_id⟩

end GapPresheafInterchangeDiagrams.Proofs
