import GapUnblockJB605.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB605.Proofs
open GapUnblockJB605 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ s
  exact ContinuousMap.idealOfSet_closed ℝ s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ _ s
  exact ContinuousMap.setOfIdeal_ofSet_eq_interior ℝ s⟩

end GapUnblockJB605.Proofs
