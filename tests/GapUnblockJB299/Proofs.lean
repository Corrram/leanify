import GapUnblockJB299.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB299.Proofs
open GapUnblockJB299 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X B h
  exact h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro D
  exact D.1.2.emb_strictMono D.2⟩

end GapUnblockJB299.Proofs
