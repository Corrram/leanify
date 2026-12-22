import GapGraphPartitionsData.Article

namespace GapGraphPartitionsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro V G H rfl
  exact H.2.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro V G P rfl A h
  exact P.2.independent A h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro V G H rfl t rfl h
  exact congrArg Nat.cast (H.2.2.2.card_parts.resolve_right (by intro hz; simp [hz] at h))⟩

end GapGraphPartitionsData.Proofs
