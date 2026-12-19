import GapFreeModulePresentations.Article

namespace GapFreeModulePresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ M
  exact ModuleCat.shortExact_projectiveShortComplex M⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ M
  change Module.Free R M.projectiveShortComplex.X₂
  infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ M
  rfl⟩

end GapFreeModulePresentations.Proofs
