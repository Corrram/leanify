import GapShrunkYonedaInitialObjects.Article

namespace GapShrunkYonedaInitialObjects.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X⟩
  exact (CategoryTheory.Functor.Elements.isInitialElementsMkShrinkYonedaObjObjEquivId.{0} X).hom_ext _ _⟩

end GapShrunkYonedaInitialObjects.Proofs
