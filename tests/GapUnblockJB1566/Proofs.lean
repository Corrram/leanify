import GapUnblockJB1566.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1566.Proofs
open GapUnblockJB1566 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.comp
  let _ := z.t2
  exact ContinuousMap.setOfIdeal_ofSet_of_isOpen ℝ z.U.isOpen⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.comp
  let _ := z.t2
  exact (ContinuousMap.idealOpensGI E ℝ).gc _ _⟩

end GapUnblockJB1566.Proofs
