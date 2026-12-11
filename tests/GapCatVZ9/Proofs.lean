import GapCatVZ9.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatVZ9.Proofs
open GapCatVZ9 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; rw [dite_eq_left h]; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; rw [dite_eq_left h]; infer_instance⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; exact ⟨inferInstance, inferInstance⟩, by
  unfold claim2; intros; rename_i h; rw [dite_eq_left (CategoryTheory.IsIso.mono_of_iso _), dite_eq_left (CategoryTheory.IsIso.mono_of_iso _)]; refine (CategoryTheory.HasSubobjectClassifier.unique _ _ ((CategoryTheory.HasSubobjectClassifier.isPullback_χ (CategoryTheory.CategoryStruct.id _)).of_iso' (@CategoryTheory.asIso _ _ _ _ _ h) (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _) ?_ ?_ ?_ ?_)).symm <;> first | (simp; done) | exact (CategoryTheory.HasSubobjectClassifier.exists_classifier.some.isTerminalΩ₀).hom_ext _ _⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; assumption, by
  unfold claim3; intros; rename_i h; rw [dite_eq_left h]; infer_instance⟩

theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; assumption, by
  unfold claim4; intros; rename_i h; rw [dite_eq_left h]; infer_instance⟩
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; assumption, by
  unfold claim5; intros; rename_i h; rw [dite_eq_left h]; infer_instance⟩

theorem proof6 : obligation6 := ⟨by unfold meaningful6; intros; assumption, by
  unfold claim6; intros; rename_i h; rw [dite_eq_left h]; infer_instance⟩
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intros; rename_i h; exact VZSCHasHomologyLeft h.1, by
  unfold claim7; intros; rename_i h; obtain ⟨h1, h2⟩ := h; obtain ⟨w, hw⟩ := h2; rw [dite_eq_left (VZSCHasHomologyLeft h1)]; have := h1.2; have := hw.epi_toCycles; infer_instance⟩

theorem proof8 : obligation8 := ⟨by unfold meaningful8; intros; rename_i h; exact VZSCHasHomologyRight h.1, by
  unfold claim8; intros; rename_i h; obtain ⟨h1, h2⟩ := h; obtain ⟨w, hw⟩ := h2; rw [dite_eq_left (VZSCHasHomologyRight h1)]; have := h1.2; have := hw.mono_fromOpcycles; infer_instance⟩
theorem proof9 : obligation9 := ⟨by unfold meaningful9; intros; assumption, by
  unfold claim9; intros; rename_i h; obtain ⟨h1, h2⟩ := h; rw [dite_eq_left ⟨h1, h2⟩]; have := h1.2; have := CategoryTheory.mono_of_mono_fac ((CategoryTheory.ShortComplex.mk _ _ h1.1).liftCycles_i _ h2); infer_instance⟩

theorem proof10 : obligation10 := ⟨by unfold meaningful10; intros; assumption, by
  unfold claim10; intros; rename_i h; obtain ⟨h1, h2⟩ := h; rw [dite_eq_left ⟨h1, h2⟩]; have := h1.2; have := CategoryTheory.epi_of_epi_fac ((CategoryTheory.ShortComplex.mk _ _ h1.1).p_descOpcycles _ h2); infer_instance⟩
theorem proof11 : obligation11 := ⟨by unfold meaningful11; intros; rename_i h; exact ⟨VZSCHasHomologyLeft h, VZSCHasHomologyRight h⟩, by
  unfold claim11; intros; rename_i h; rw [dite_eq_left ⟨VZSCHasHomologyLeft h, VZSCHasHomologyRight h⟩]; have := h.2; infer_instance⟩

theorem proof12 : obligation12 := ⟨by unfold meaningful12; intros; assumption, by
  unfold claim12; intros; rename_i h; rw [dite_eq_left h]; infer_instance⟩
theorem proof13 : obligation13 := ⟨by unfold meaningful13; intros; assumption, by
  unfold claim13; intros; rename_i h; rw [dite_eq_left h]; infer_instance⟩

theorem proof14 : obligation14 := ⟨by unfold meaningful14; intros; assumption, by
  unfold claim14; intros; rename_i h; rw [dite_eq_left h]; exact CategoryTheory.mono_of_mono_fac (CategoryTheory.Limits.kernel.lift_ι _ _ _)⟩
end GapCatVZ9.Proofs
