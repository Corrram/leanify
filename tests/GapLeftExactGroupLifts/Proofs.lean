import GapLeftExactGroupLifts.Article

namespace GapLeftExactGroupLifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨b⟩,F⟩
  exact CategoryTheory.Functor.map_id _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,⟨b⟩,F⟩
  exact CategoryTheory.Functor.map_id _ _⟩

end GapLeftExactGroupLifts.Proofs
