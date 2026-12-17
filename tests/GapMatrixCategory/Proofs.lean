import GapMatrixCategory.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMatrixCategory.Proofs
open GapMatrixCategory Leanify.Types CategoryTheory

theorem singletonIso {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C]
    {X Y : C} (h : Nonempty (X ≅ Y)) :
    JFMatrixObjectIsoOf (JFMatrixSingletonOf Y) (JFMatrixSingletonOf X) :=
  ⟨(CategoryTheory.Mat_.embedding C).mapIso h.some⟩

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ X Y A B ha hb h
  subst A B
  exact singletonIso h⟩

end GapMatrixCategory.Proofs
