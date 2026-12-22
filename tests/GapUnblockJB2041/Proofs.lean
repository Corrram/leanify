import GapUnblockJB2041.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2041.Proofs
open GapUnblockJB2041 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact ⟨z.b.ind z.x z.h,(z.b.eventuallyEq_one z.x z.h).eq_of_nhds⟩⟩

end GapUnblockJB2041.Proofs
