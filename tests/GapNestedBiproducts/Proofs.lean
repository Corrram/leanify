import GapNestedBiproducts.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapNestedBiproducts.Proofs
open GapNestedBiproducts Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c z S
  let := S.a
  let := S.b
  exact (inferInstance : CategoryTheory.IsIso (CategoryTheory.Limits.biproductBiproductIso S.I S.X).hom)⟩

end GapNestedBiproducts.Proofs
