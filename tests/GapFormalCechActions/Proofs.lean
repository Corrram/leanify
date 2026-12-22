import GapFormalCechActions.Article

namespace GapFormalCechActions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,U,⟨h⟩⟩
  exact CategoryTheory.Functor.map_id _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,I,U,⟨h⟩⟩
  exact CategoryTheory.Functor.map_id _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,U,I,⟨h⟩⟩
  exact IsLimit.lift_self _⟩

end GapFormalCechActions.Proofs
