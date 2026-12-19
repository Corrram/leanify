import GapOppositeRingCongruences.Article

namespace GapOppositeRingCongruences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,c⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,c,d⟩
  exact (RingCon.opOrderIso (R := R)).le_iff_le⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,c,d⟩
  exact (RingCon.correspondence (c := c)).symm_apply_apply d⟩

end GapOppositeRingCongruences.Proofs
