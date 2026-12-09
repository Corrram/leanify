import GapReopenedB2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReopenedB2.Proofs
open GapReopenedB2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; subst_vars; exact Height.one_le_mulHeight _⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; subst_vars; exact Height.logHeight_nonneg _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; subst_vars; exact Nat.cast_nonneg _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; subst_vars; exact Height.one_le_mulHeight₁ _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; subst_vars; exact Height.logHeight_nonneg _⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; subst_vars; rename_i h; split_ifs with h1; exacts [absurd h1.1 h, rfl]⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; subst_vars; split_ifs; simp_all⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; obtain ⟨hl, _⟩ := h; exact hl⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; subst_vars; rename_i h; split_ifs with h1; exacts [absurd h1.2.1 h, rfl]⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; subst_vars; rename_i h; split_ifs; exact conformalFactorAt_pos h⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; split_ifs with h; exacts [by intro i j hij; unfold LDL.diag Matrix.diagonal; simp [hij], by intro i j _; rfl]⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rfl⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rename_i h; exact Distribution.IsVanishingOn.mono h.2 h.1⟩

end GapReopenedB2.Proofs
