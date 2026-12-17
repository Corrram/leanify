import GapStackRuntimeData.Article

namespace GapStackRuntimeData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro c n rfl m rfl
  exact Nat.cast_le.mpr (c.2.outputsFun c.1.x).steps_le_m⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro c n rfl m rfl
  exact Nat.cast_le.mpr (c.2.outputsFun c.1.x).steps_le_m⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro c d rfl
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro c d rfl
  rfl⟩

end GapStackRuntimeData.Proofs
