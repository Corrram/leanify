import GapRestrictedArrows.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRestrictedArrows.Proofs
open GapRestrictedArrows Leanify.Types CategoryTheory

theorem squareLeft {C : Type} [Leanify.Types.SmallCategory C] (P : JFCellSquareOf C)
    (h : JFCellArrowIsoOf P) : JFCellLeftIsoOf P := by
  let _ : IsIso (X := P.2.1) (Y := P.2.2.1) P.2.2.2 := h
  exact ((MorphismProperty.Arrow.forget (UMorphismPropertyOf P.1) ⊤ ⊤) ⋙ Arrow.leftFunc).map_isIso P.2.2.2

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i W A h
  change A.1 = W at h
  subst W
  exact A.2.prop⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h
  exact squareLeft _ h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i W A h
  have k : A.2.1 = W := h.2
  subst W
  exact A.2.2.2.prop⟩

end GapRestrictedArrows.Proofs
