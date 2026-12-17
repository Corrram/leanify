import GapAssociatedCategories.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAssociatedCategories.Proofs
open GapAssociatedCategories Leanify.Types CategoryTheory

theorem uniqueMonoid (M : JFMonCatOf) : JFCatUniqueObjOf (JFMonoidCategoryOf M) :=
  ⟨⟨⟨SingleObj.star M⟩, fun x => by cases x; rfl⟩⟩

unseal JFSetCatOf in
theorem notThin (I : JFSetCatOf) (h : JFCatHasObjOf (JFPairwiseCategoryOf I)) :
    ¬ JFCatThinOf (JFPairwiseCategoryOf I) := by
  intro t
  have ne : Nonempty I := by
    obtain ⟨i⟩ := h
    change CategoryTheory.Pairwise I at i
    cases i with
    | single x => exact ⟨x⟩
    | pair x _ => exact ⟨x⟩
  let x := ne.some
  have e := t (CategoryTheory.Pairwise.pair x x) (CategoryTheory.Pairwise.single x) (CategoryTheory.Pairwise.Hom.left x x) (CategoryTheory.Pairwise.Hom.right x x)
  cases e


theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  subst_vars
  apply uniqueMonoid⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  subst_vars
  apply notThin
  assumption⟩

end GapAssociatedCategories.Proofs
