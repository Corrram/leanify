import GapPresheafInterchangeLimits.Article

namespace GapPresheafInterchangeLimits.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,A,K,⟨h⟩,⟨l⟩⟩
  exact (PreservesFiniteLimitsOfIsFilteredCostructuredArrowYonedaAux.isoAux A K).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,A,K,⟨h⟩,⟨l⟩,⟨r⟩⟩
  exact (PreservesFiniteLimitsOfIsFilteredCostructuredArrowYonedaAux.iso A K).inv_hom_id⟩

end GapPresheafInterchangeLimits.Proofs
