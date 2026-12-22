import GapUnblockJB91.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB91.Proofs
open GapUnblockJB91 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ B x
  exact ⟨B.2.indexAt x, B.2.mem_baseSet_at x⟩⟩

end GapUnblockJB91.Proofs
