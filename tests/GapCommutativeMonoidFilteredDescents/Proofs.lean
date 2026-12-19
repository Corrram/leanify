import GapCommutativeMonoidFilteredDescents.Article

namespace GapCommutativeMonoidFilteredDescents.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,F,⟨h⟩,t,i⟩
  exact (CommMonCat.FilteredColimits.colimitCoconeIsColimit F).fac t i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,j,F,⟨h⟩,t,i⟩
  exact (AddCommMonCat.FilteredColimits.colimitCoconeIsColimit F).fac t i⟩

end GapCommutativeMonoidFilteredDescents.Proofs
