import GapModuleStageClasses.Article

namespace GapModuleStageClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ I _ D x _
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ I _ D x _
  rfl⟩

end GapModuleStageClasses.Proofs
