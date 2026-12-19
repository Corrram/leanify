import GapUnblockJB1923.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1923.Proofs
open GapUnblockJB1923 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact (Homeomorph.prodSumDistrib (X := E) (Y := E) (Z := E)).symm_apply_apply _⟩

end GapUnblockJB1923.Proofs
