import GapInducedQuotient.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInducedQuotient.Proofs
open GapInducedQuotient Leanify.Types CategoryTheory

theorem inducedHasObject {I C : Type} [Leanify.Types.SmallCategory C] [Nonempty I] (f : I → C) :
    JFCatHasObjOf (JFInducedCategoryOf f) :=
  ⟨Classical.arbitrary I⟩

theorem quotientSound {C : Type} [Leanify.Types.SmallCategory C]
    {r : ArrowsOf C → ArrowsOf C → Prop} {X Y : C} {f g : X ⟶ Y}
    (h : VDRelatedOf g f r) : JFQuotientIdentifiedOf g r f :=
  ⟨rfl, rfl, CategoryTheory.Quotient.sound (VDHomRel r) h⟩

theorem quotientHasObject {C : Type} [Leanify.Types.SmallCategory C] [Nonempty C]
    (r : ArrowsOf C → ArrowsOf C → Prop) : JFCatHasObjOf (JFCategoryQuotientOf r) :=
  ⟨(CategoryTheory.Quotient.functor (VDHomRel r)).obj (Classical.arbitrary C)⟩


theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  subst_vars
  apply inducedHasObject⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  subst_vars
  apply quotientHasObject⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i h
  exact quotientSound h⟩

end GapInducedQuotient.Proofs
