import GapYonedaCollectionProjection.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapYonedaCollectionProjection.Proofs
open GapYonedaCollectionProjection Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact yonedaEquiv.apply_symm_apply A.2.2.2.1⟩

end GapYonedaCollectionProjection.Proofs
