import GapSortJF48.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF48.Proofs
open GapSortJF48 Leanify.Types CategoryTheory AlgebraicGeometry

/- freemon -/
unseal Leanify.Types.JFSetCatOf in
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; exact (MonCat.adj).leftAdjoint_preservesColimits⟩
/- freegrp -/
unseal Leanify.Types.JFSetCatOf in
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; subst_vars; exact ⟨GrpCat.adj⟩⟩
/- unitsmon -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; subst_vars; exact ⟨GrpCat.forget₂MonAdj⟩⟩

end GapSortJF48.Proofs
