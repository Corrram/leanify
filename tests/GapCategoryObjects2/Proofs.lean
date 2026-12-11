import GapCategoryObjects2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCategoryObjects2.Proofs
open GapCategoryObjects2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact CategoryTheory.IsIso.of_groupoid _⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; simp⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; simp⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; simp⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; simp⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; simp⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; simp⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; simp⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; simp⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; simp⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; simp⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; simp⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; simp⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; simp⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; assumption⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; assumption⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; assumption⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; assumption⟩

end GapCategoryObjects2.Proofs
