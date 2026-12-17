import GapDifferentialObjects.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDifferentialObjects.Proofs
open GapDifferentialObjects Leanify.Types CategoryTheory

theorem degreeOne {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [Limits.HasZeroObject C]
    [PretriangulatedCat C] (A : JFShDiffOf C) : JFShHomDegreeOf (JFShDifferentialOf A) = 1 := by
  change ((1 : ℤ) : ℝ) = 1
  exact Int.cast_one

theorem forgetIso {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [Limits.HasZeroObject C]
    [PretriangulatedCat C] (f : JFShDiffMapOf C) (h : JFShDiffIsoOf f) : JFShDiffIsoBaseOf f := by
  let _ : IsIso (X := f.1) (Y := f.2.1) f.2.2 := h
  exact (DifferentialObject.forget ℤ C).map_isIso f.2.2

theorem componentZero {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C]
    (A : JFShGrDiffOf C) (h : JFShGrDiffComponentOf A) : JFShGrDiffZeroOf A := by
  exact funext h

theorem zeroSource {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [Limits.HasZeroObject C]
    [PretriangulatedCat C] {f : JFShHomOf C} (h : Limits.IsZero (JFShHomSourceOf f)) :
    JFShHomZeroOf f := by
  exact h.eq_of_src _ _


theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply degreeOne⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h
  exact forgetIso _ h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i h
  exact componentZero _ h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  rename_i h
  exact zeroSource h⟩

end GapDifferentialObjects.Proofs
