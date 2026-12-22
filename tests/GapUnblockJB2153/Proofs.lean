import GapUnblockJB2153.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2153.Proofs
open GapUnblockJB2153 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact z.d.domChart_mem_maximalAtlas⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact z.I.left_inv _⟩

end GapUnblockJB2153.Proofs
