import GapSemiringQuotientDescents.Article

namespace GapSemiringQuotientDescents.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits SemiRingCat.FilteredColimits.colimitCoconeIsColimit

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,F,⟨u⟩,s,i,x⟩
  exact descAddMonoidHom_quotMk s x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,j,F,⟨u⟩,s,i,x⟩
  exact descMonoidHom_quotMk s x⟩

end GapSemiringQuotientDescents.Proofs
