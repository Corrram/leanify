import GapRecurrenceThresholdData.Article

namespace GapRecurrenceThresholdData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact Nat.cast_pos.mpr x.2.2.2.2.2.2.n₀_gt_zero⟩

end GapRecurrenceThresholdData.Proofs
