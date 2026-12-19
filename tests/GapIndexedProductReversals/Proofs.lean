import GapIndexedProductReversals.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapIndexedProductReversals.Proofs
open GapIndexedProductReversals Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.h
  let := S.r
  exact CategoryTheory.Limits.Pi.reindex_inv_π S.e S.F S.i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let := S.h
  let := S.r
  exact CategoryTheory.Limits.Sigma.ι_reindex_hom S.e S.F S.i⟩

end GapIndexedProductReversals.Proofs
