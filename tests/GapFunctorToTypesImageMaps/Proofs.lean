import GapFunctorToTypesImageMaps.Article

namespace GapFunctorToTypesImageMaps.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,G,a,d⟩
  exact IsImage.lift_fac _ _⟩

end GapFunctorToTypesImageMaps.Proofs
