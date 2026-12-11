import GapCatOZ7.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatOZ7.Proofs
open GapCatOZ7 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨h1, h2⟩ := h; rw [dite_eq_left_of_eq_true (eq_true h1)]; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨h1, h2⟩ := h; rw [dite_eq_left_of_eq_true (eq_true h1)]; infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; rw [dite_eq_left_of_eq_true (eq_true h)]; infer_instance⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; rw [dite_eq_left_of_eq_true (eq_true h)]; infer_instance⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; rw [dite_eq_left_of_eq_true (eq_true h)]; infer_instance⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; rw [dite_eq_left_of_eq_true (eq_true h)]; infer_instance⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; have := h.fst; have := h.snd; exact (CategoryTheory.Functor.mapBiprod _ _ _).isIso_hom⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; have := h.fst; have := h.snd; exact (CategoryTheory.Functor.mapBiproduct _ _).isIso_hom⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; exact CategoryTheory.Functor.IsEventuallyConstantFrom.isIso_map h _ ‹_›⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i h; exact CategoryTheory.Functor.IsEventuallyConstantTo.isIso_map h _ ‹_›⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i f h; exact ⟨⟨(CategoryTheory.Limits.imageMonoIsoSource f).hom, by rw [← CategoryTheory.cancel_mono f]; simp, by rw [← CategoryTheory.cancel_mono (CategoryTheory.Limits.image.ι f)]; simp⟩⟩⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h; obtain ⟨h1, h2⟩ := h; exact CategoryTheory.Functor.map_isZero _ h2⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; infer_instance⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; infer_instance⟩

end GapCatOZ7.Proofs
