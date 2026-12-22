import GapEmbeddingRings.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapEmbeddingRings.Proofs
open GapEmbeddingRings Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h A
  exact add_neg_cancel A⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC h g A
  exact add_neg_cancel A.2.2⟩

end GapEmbeddingRings.Proofs
