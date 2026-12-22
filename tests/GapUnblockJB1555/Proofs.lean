import GapUnblockJB1555.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1555.Proofs
open GapUnblockJB1555 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact (TopCat.isOpenEmbedding_iff z.g).mp z.hg |>.comp ((TopCat.isOpenEmbedding_iff z.f).mp z.hf)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact (((TopCat.isOpenEmbedding_iff z.g).mp z.hg).comp ((TopCat.isOpenEmbedding_iff z.f).mp z.hf)).isOpen_range⟩

end GapUnblockJB1555.Proofs
