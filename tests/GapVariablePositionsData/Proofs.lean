import GapVariablePositionsData.Article

namespace GapVariablePositionsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X L
  exact Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr L.2.proper)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X S m rfl n rfl
  apply Nat.cast_le.mpr
  simpa only [Nat.card_fin] using Set.ncard_le_card {j | ∃ k, S.2.2.idxFun j = Sum.inr k}⟩

end GapVariablePositionsData.Proofs
