import GapUnblockJB1825.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1825.Proofs
open GapUnblockJB1825 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.hk
  exact (ProbabilityTheory.Kernel.seq z.k z.n).bound_lt_top⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.hk
  exact (ProbabilityTheory.Kernel.seq z.k z.n).measure_le_bound _ _⟩

end GapUnblockJB1825.Proofs
