import GapBoundedHomotopyFunctorComposition.Article

namespace GapBoundedHomotopyFunctorComposition.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,F,G,H,⟨u⟩,⟨v⟩,⟨w⟩,e⟩
  exact (CategoryTheory.Functor.mapHomotopyCategoryPlusCompIso e).hom_inv_id⟩

end GapBoundedHomotopyFunctorComposition.Proofs
