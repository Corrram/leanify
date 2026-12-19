import GapElementCategoryCones.Article

namespace GapElementCategoryCones.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,A,F,k⟩
  exact CategoryTheory.Functor.Elements.CreatesLimitsAux.π_liftedConeElement' F k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,A,F,⟨h⟩,⟨k⟩⟩
  exact (CategoryTheory.Functor.Elements.CreatesLimitsAux.isValidLift F).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,J,j,A,F,⟨h⟩,⟨k⟩⟩
  exact IsLimit.lift_self _⟩

end GapElementCategoryCones.Proofs
