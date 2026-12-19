import GapUnblockJB1820.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1820.Proofs
open GapUnblockJB1820 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.hk
  change ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.Kernel.mapOfMeasurable z.k z.g z.hg)
  rw [ProbabilityTheory.Kernel.mapOfMeasurable_eq_map]
  exact ProbabilityTheory.Kernel.IsMarkovKernel.map z.k z.hg⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ⟨fun w => z.hk.isProbabilityMeasure (z.f w)⟩⟩

end GapUnblockJB1820.Proofs
