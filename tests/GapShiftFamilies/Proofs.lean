import GapShiftFamilies.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapShiftFamilies.Proofs
open GapShiftFamilies Leanify.Types CategoryTheory

theorem familyIso {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
    [Preadditive D] [Limits.HasZeroObject D] [PretriangulatedCat D] (f : JFShFamilyMapOf C D)
    (h : JFShFamilyIsoOf f) : JFShFamilyTermIsoOf f := by
  let _ : IsIso (X := f.1) (Y := f.2.1) f.2.2 := h
  intro i
  exact (SingleFunctors.evaluation C D i).map_isIso f.2.2

theorem sequenceIso {C D : Type} [Leanify.Types.SmallCategory C] [Preadditive C]
    [Limits.HasZeroObject C] [PretriangulatedCat C] [Leanify.Types.SmallCategory D]
    (S : JFShSequenceOf C D) {F : UFunctorOf C D} (h : JFShSequenceForOf F S) :
    Nonempty (JFShSequenceZeroOf S ≅ F) := by
  change S.1 = F at h
  subst F
  exact ⟨S.2.isoZero⟩


theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h i
  exact familyIso _ h i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply sequenceIso
  assumption⟩

end GapShiftFamilies.Proofs
