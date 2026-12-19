import GapUnblockJB1828.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1828.Proofs
open GapUnblockJB1828 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.hk
  change ProbabilityTheory.IsMarkovKernel z.k.condKernelUnitReal
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.hk
  change ProbabilityTheory.IsMarkovKernel z.k.condKernelUnitBorel
  infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.hk
  exact (ProbabilityTheory.Kernel.apply_eq_measure_condKernel_of_compProd_eq (z.k.disintegrate z.k.condKernelUnitReal) ()).trans (ProbabilityTheory.Kernel.apply_eq_measure_condKernel_of_compProd_eq (z.k.disintegrate z.k.condKernelUnitBorel) ()).symm⟩

end GapUnblockJB1828.Proofs
