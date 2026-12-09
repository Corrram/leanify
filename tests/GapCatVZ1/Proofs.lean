import GapCatVZ1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatVZ1.Proofs
open GapCatVZ1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨w, -⟩ := h; exact ⟨w, inferInstance⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨w, h⟩ := h; exact ⟨w, inferInstance⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨w, h⟩ := h; exact ⟨w, inferInstance⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h0; obtain ⟨⟨w, h⟩, ⟨w2, _, ⟨e⟩⟩⟩ := h0; exact ((CategoryTheory.ShortComplex.exact_iff_isZero_homology _).1 h).of_iso e.symm⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; obtain ⟨w, h, -⟩ := h; exact ⟨w, h⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; obtain ⟨w, h, -⟩ := h; exact ⟨w, h⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; obtain ⟨w, _, ⟨e⟩⟩ := h; exact ⟨w, inferInstance, ⟨(CategoryTheory.ShortComplex.leftHomologyIso _).trans e⟩⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; obtain ⟨w, _, ⟨e⟩⟩ := h; exact ⟨w, inferInstance, ⟨(CategoryTheory.ShortComplex.rightHomologyIso _).trans e⟩⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; obtain ⟨h, -⟩ := h; exact h⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i h; obtain ⟨h, -⟩ := h; exact h⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i h; exact h.mem⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h; exact h.mem⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i h; exact h.mem⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rename_i h0; exact ⟨h0.1.mem, h0.2.mem⟩⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; rename_i h0; exact ⟨h0.1.mem, h0.2.mem⟩⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; assumption⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; assumption⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; rename_i h0; exact ⟨h0.1, h0.2⟩⟩

end GapCatVZ1.Proofs
