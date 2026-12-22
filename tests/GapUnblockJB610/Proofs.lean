import GapUnblockJB610.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB610.Proofs
open GapUnblockJB610 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro M _ z
  simpa [DiscreteConvolution.addConvolution, -smul_eq_mul] using z.h.tsum_const_smul z.c⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro M _ z
  simpa [DiscreteConvolution.addConvolution, -smul_eq_mul] using z.h.tsum_const_smul z.c⟩

end GapUnblockJB610.Proofs
