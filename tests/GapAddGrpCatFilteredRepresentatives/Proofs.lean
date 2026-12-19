import GapAddGrpCatFilteredRepresentatives.Article

namespace GapAddGrpCatFilteredRepresentatives.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,F,⟨h⟩,s,k⟩
  exact (AddGrpCat.FilteredColimits.colimitCoconeIsColimit F).fac s k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,j,F,⟨h⟩,u,v,⟨p⟩⟩
  exact AddGrpCat.FilteredColimits.colimitNegAux_eq_of_rel F u v p⟩

end GapAddGrpCatFilteredRepresentatives.Proofs
