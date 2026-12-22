import GapKernelEvaluationData.Article

namespace GapKernelEvaluationData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ p
  rfl⟩

end GapKernelEvaluationData.Proofs
