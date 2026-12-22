import GapUnblockJB69.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB69.Proofs
open GapUnblockJB69 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro I _ _ A
  exact star_star A⟩

end GapUnblockJB69.Proofs
