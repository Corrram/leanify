import GapSortJF66.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF66.Proofs
open GapSortJF66 Leanify.Types CategoryTheory AlgebraicGeometry

/- unitscommmon -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; subst_vars; exact ⟨CommGrpCat.forget₂CommMonAdj⟩⟩
/- abelianization -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; subst_vars; exact ⟨GrpCat.abelianizeAdj⟩⟩

end GapSortJF66.Proofs
