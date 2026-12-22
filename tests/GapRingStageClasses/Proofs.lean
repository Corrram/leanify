import GapRingStageClasses.Article

namespace GapRingStageClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro I _ D x _
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro I _ D x _
  rfl⟩

end GapRingStageClasses.Proofs
