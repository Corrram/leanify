import GapGradedShortHomology.Article

namespace GapGradedShortHomology.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,S⟩
  exact ((ShortComplex.HomologyData.ofAbelian S).iso).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,K⟩
  exact CategoryTheory.Functor.map_id _ _⟩

end GapGradedShortHomology.Proofs
