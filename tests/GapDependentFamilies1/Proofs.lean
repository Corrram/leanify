import GapDependentFamilies1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDependentFamilies1.Proofs
open GapDependentFamilies1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; subst_vars; rename_i hA x h; exact ((hA x).mp h).2⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; subst_vars; rename_i h; exact And.right h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; assumption⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; subst_vars; simp only [Equiv.apply_symm_apply]; rfl⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; subst_vars; simp only [Equiv.apply_symm_apply]; rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; subst_vars; simp only [Equiv.apply_symm_apply, one_mul, Equiv.symm_apply_apply]⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; subst_vars; simp only [mul_comm]⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; subst_vars; simp⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rfl⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; subst_vars; simp only [Equiv.apply_symm_apply, mul_one, Equiv.symm_apply_apply]⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; subst_vars; simp [pow_two]⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; subst_vars; simp only [Equiv.apply_symm_apply]; rfl⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; subst_vars; simp only [mul_comm]⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; subst_vars; simp only [Equiv.apply_symm_apply]; rfl⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; subst_vars; simp only [mul_comm]⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; assumption⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; rename_i h; obtain ⟨s⟩ := h; exact ⟨s.toGSMul⟩⟩

end GapDependentFamilies1.Proofs
