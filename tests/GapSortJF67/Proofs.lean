import GapSortJF67.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF67.Proofs
open GapSortJF67 Leanify.Types CategoryTheory AlgebraicGeometry

/- discrete -/
unseal Leanify.Types.JFSetCatOf in
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; subst_vars; exact ⟨TopCat.adj₁⟩⟩
/- indiscrete -/
unseal Leanify.Types.JFSetCatOf in
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; subst_vars; exact ⟨TopCat.adj₂⟩⟩

end GapSortJF67.Proofs
