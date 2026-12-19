import GapCondensedSetSheafExtension.Article

namespace GapCondensedSetSheafExtension.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro S
  exact ⟨(Condensed.StoneanCompHaus.equivalence (Type 1)).unitIso.app S⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro S
  exact ⟨(Condensed.ProfiniteCompHaus.equivalence (Type 1)).unitIso.app S⟩⟩

end GapCondensedSetSheafExtension.Proofs
