import GapMarkedLieRootKernels.Article

namespace GapMarkedLieRootKernels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ _ L _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ _ L _ _ x
  rfl⟩

end GapMarkedLieRootKernels.Proofs
