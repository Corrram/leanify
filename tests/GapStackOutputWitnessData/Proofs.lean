import GapStackOutputWitnessData.Article

namespace GapStackOutputWitnessData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro u w n rfl m rfl rfl
  exact Nat.cast_le.mpr w.2.2.2.2.steps_le_m⟩

end GapStackOutputWitnessData.Proofs
