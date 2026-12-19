import GapBiproductComplexRetractions.Article

namespace GapBiproductComplexRetractions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y⟩
  exact (Splitting.ofHasBinaryBiproduct X Y).f_r⟩

end GapBiproductComplexRetractions.Proofs
