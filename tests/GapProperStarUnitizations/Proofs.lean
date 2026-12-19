import GapProperStarUnitizations.Article

namespace GapProperStarUnitizations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ _ A _ _ _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ _ A _ _ _ _ x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ _ A _ _ _ _ x
  rfl⟩

end GapProperStarUnitizations.Proofs
