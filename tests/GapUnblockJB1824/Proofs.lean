import GapUnblockJB1824.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1824.Proofs
open GapUnblockJB1824 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.hk
  exact congrArg (fun k : ProbabilityTheory.Kernel z.X z.Y => (⟨z.X, z.Y, k⟩ : JBKernelArrowOf)) (ProbabilityTheory.Kernel.kernel_sum_seq z.k)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.hk
  exact ProbabilityTheory.Kernel.measure_sum_seq z.k z.x⟩

end GapUnblockJB1824.Proofs
