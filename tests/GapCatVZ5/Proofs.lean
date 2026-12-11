import GapCatVZ5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatVZ5.Proofs
open GapCatVZ5 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; infer_instance⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; infer_instance⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; infer_instance⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; infer_instance⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; infer_instance⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; infer_instance⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; exact ⟨fun _ _ _ _ => trivial⟩⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; open ZeroObject in exact ⟨⟨0, CategoryTheory.Limits.isZero_zero _, fun _ _ _ => (CategoryTheory.Limits.isZero_zero _).eq_of_src _ _⟩⟩⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; open ZeroObject in exact ⟨⟨0, CategoryTheory.Limits.isZero_zero _, fun _ _ _ => (CategoryTheory.Limits.isZero_zero _).eq_of_tgt _ _⟩⟩⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i hI h; obtain ⟨h2, h3⟩ := h; exact hI.of_hom_of_source _ h2 h3⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rename_i hI h; obtain ⟨h2, h3⟩ := h; exact hI.of_hom_of_target _ h2 h3⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; rename_i h; exact CategoryTheory.IsGrothendieckAbelian.generatingMonomorphisms_le_monomorphisms _ _ h⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; infer_instance⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; infer_instance⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; infer_instance⟩

end GapCatVZ5.Proofs
