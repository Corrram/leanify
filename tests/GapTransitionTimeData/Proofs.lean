import GapTransitionTimeData.Article

namespace GapTransitionTimeData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X e r n rfl m rfl rfl
  exact Nat.cast_le.mpr e.2.2.2.2.steps_le_m⟩

end GapTransitionTimeData.Proofs
