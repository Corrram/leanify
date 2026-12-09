import GapCatU2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatU2.Proofs
open GapCatU2 Leanify.Types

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
  unfold claim6; intros; rename_i h; have := h.1; have := h.2; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; have := h.1; have := h.2; infer_instance⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; have := h.1; have := h.2; infer_instance⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; infer_instance⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; infer_instance⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; infer_instance⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; infer_instance⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; infer_instance⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; infer_instance⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; rfl⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; rfl⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; rfl⟩

theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intros; rfl⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intros; apply CategoryTheory.op_epi_of_mono⟩

end GapCatU2.Proofs
