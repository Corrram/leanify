import GapGrpCatFilteredRepresentatives.Article

namespace GapGrpCatFilteredRepresentatives.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,F,⟨h⟩,s,k⟩
  exact (GrpCat.FilteredColimits.colimitCoconeIsColimit F).fac s k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,j,F,⟨h⟩,u,v,⟨p⟩⟩
  exact GrpCat.FilteredColimits.colimitInvAux_eq_of_rel F u v p⟩

end GapGrpCatFilteredRepresentatives.Proofs
