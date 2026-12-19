import GapBicategoryAdjointExistence.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBicategoryAdjointExistence.Proofs
open GapBicategoryAdjointExistence Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A f h
  subst f
  exact CategoryTheory.Bicategory.IsLeftAdjoint.mk A.2.2.adj⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A f h
  subst f
  exact CategoryTheory.Bicategory.IsRightAdjoint.mk A.2.2.adj⟩

end GapBicategoryAdjointExistence.Proofs
