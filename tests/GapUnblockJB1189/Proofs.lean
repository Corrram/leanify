import GapUnblockJB1189.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1189.Proofs
open GapUnblockJB1189 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  let _ := z.m
  let _ := z.cg
  let _ := z.fin
  exact (ProbabilityTheory.Kernel.isCondKernelCDF_condKernelCDF z.k).measurable z.t⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  let _ := z.m
  let _ := z.cg
  let _ := z.fin
  exact (ProbabilityTheory.Kernel.isCondKernelCDF_condKernelCDF z.k).nonneg (z.x,z.y) z.t⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  let _ := z.m
  let _ := z.cg
  let _ := z.fin
  exact (ProbabilityTheory.Kernel.isCondKernelCDF_condKernelCDF z.k).le_one (z.x,z.y) z.t⟩

end GapUnblockJB1189.Proofs
