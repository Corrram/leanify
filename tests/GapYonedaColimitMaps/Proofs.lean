import GapYonedaColimitMaps.Article

namespace GapYonedaColimitMaps.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,G,x⟩
  exact (CategoryTheory.colimitYonedaHomEquiv F G).symm_apply_apply x⟩

end GapYonedaColimitMaps.Proofs
