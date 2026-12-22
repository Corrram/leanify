import GapArrowHomotopy.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapArrowHomotopy.Proofs
open GapArrowHomotopy Leanify.Types CategoryTheory

theorem symmLeft {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C]
    {X Y : Arrow C} {f g : X ⟶ Y} (h : JFLeftArrowHtOf (C := C) g f) : JFLeftArrowHtOf (C := C) f g := by
  obtain ⟨_, _, ⟨k⟩⟩ := h
  exact ⟨rfl, rfl, ⟨k.symm⟩⟩

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C
  intros
  rename_i h
  exact symmLeft (C := C) h⟩

theorem symmRight {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C]
    {X Y : Arrow C} {f g : X ⟶ Y} (h : JFRightArrowHtOf (C := C) g f) : JFRightArrowHtOf (C := C) f g := by
  obtain ⟨_, _, ⟨k⟩⟩ := h
  exact ⟨rfl, rfl, ⟨k.symm⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C
  intros
  rename_i h
  exact symmRight (C := C) h⟩

end GapArrowHomotopy.Proofs
