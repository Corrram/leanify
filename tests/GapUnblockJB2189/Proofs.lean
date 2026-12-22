import GapUnblockJB2189.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2189.Proofs
open GapUnblockJB2189 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact MeasureTheory.indicatorConstLp_sub⟩

end GapUnblockJB2189.Proofs
