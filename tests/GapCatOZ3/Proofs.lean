import GapCatOZ3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatOZ3.Proofs
open GapCatOZ3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨c, hc, h⟩ := h; exact ⟨c, hc, h.isUniversal⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨c, hc, h⟩ := h; exact ⟨c, hc, ⟨h.isColimit⟩⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; exact CategoryTheory.NatTrans.Equifibered.of_isIso _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; exact CategoryTheory.NatTrans.Coequifibered.of_isIso _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; infer_instance⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; infer_instance⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; exact ⟨⟨⟨CategoryTheory.Limits.coprod.inl, by simp⟩⟩⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; exact ⟨⟨⟨CategoryTheory.Limits.pushout.inl _ _, by simp⟩⟩⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact ⟨CategoryTheory.Iso.refl _⟩⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; assumption⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; assumption⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; exact ⟨CategoryTheory.Iso.refl _⟩⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; assumption⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; exact ⟨CategoryTheory.Iso.refl _⟩⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; assumption⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; infer_instance⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; infer_instance⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; infer_instance⟩

end GapCatOZ3.Proofs
