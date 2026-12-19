import GapUnblockJB2044.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2044.Proofs
open GapUnblockJB2044 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  rw [(DiscreteQuotient.mk z.q.toSetoid z.q.isOpen_setOfPred_rel).fiber_eq]; exact z.q.isOpen_setOfPred_rel _⟩

end GapUnblockJB2044.Proofs
