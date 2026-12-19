import GapPlacedModuleGenerators.Article

namespace GapPlacedModuleGenerators.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ M _ _ x
  classical
  exact congrArg (fun z : x.2.1 →₀ M => z x.2.2.1) (Module.Presentation.finsupp_var x.1 x.2.1 x.2.2.1 x.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ M _ _ x
  classical
  simp⟩

end GapPlacedModuleGenerators.Proofs
