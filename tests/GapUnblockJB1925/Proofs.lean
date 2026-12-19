import GapUnblockJB1925.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1925.Proofs
open GapUnblockJB1925 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact (WithTop.MeasurableEquiv.neTopEquiv (ι := ℝ)).apply_symm_apply _⟩

end GapUnblockJB1925.Proofs
