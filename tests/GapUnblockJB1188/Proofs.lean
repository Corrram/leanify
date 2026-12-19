import GapUnblockJB1188.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1188.Proofs
open GapUnblockJB1188 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  let _ := z.m
  let _ := z.cg
  let _ := z.fin
  exact (ProbabilityTheory.Kernel.isCondKernelCDF_condKernelCDF z.k).setIntegral z.x z.hs z.t⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  let _ := z.m
  let _ := z.cg
  let _ := z.fin
  exact (ProbabilityTheory.Kernel.isCondKernelCDF_condKernelCDF z.k).integrable z.x z.t⟩

end GapUnblockJB1188.Proofs
