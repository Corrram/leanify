import GapUnblockJB2045.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2045.Proofs
open GapUnblockJB2045 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact (DiscreteQuotient.mk z.q.toSetoid z.q.isOpen_setOfPred_rel).proj_continuous⟩

end GapUnblockJB2045.Proofs
