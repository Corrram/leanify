import GapCondensedKanRestrictions.Article

namespace GapCondensedKanRestrictions.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro S
  exact ⟨(Condensed.ProfiniteCompHaus.equivalence (Type 1)).unitIso.app _⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro S
  exact LightCondensed.equalizerCondition _⟩

end GapCondensedKanRestrictions.Proofs
