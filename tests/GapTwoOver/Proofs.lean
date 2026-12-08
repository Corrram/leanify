import GapTwoOver.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTwoOver.Proofs
open GapTwoOver Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; assumption⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact ⟨fun t x m => by rw [trivial_lie_zero, trivial_lie_zero, smul_zero], fun t x m => by rw [trivial_lie_zero, trivial_lie_zero, smul_zero]⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; assumption⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; exact h.1⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; exact h.1⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; exact h.1⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; assumption⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; subst_vars; unfold lieModuleRankOf; split_ifs <;> positivity⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i hA h; exact ((hA _).1 h).1⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i h; obtain ⟨t, ht⟩ := h; exact ht.ne_zero⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; assumption⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h; exact h.isInvariant⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; assumption⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rfl⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; rfl⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; rfl⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; rfl⟩
end GapTwoOver.Proofs
