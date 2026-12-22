import GapUnblockQA15.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockQA15.Proofs
open GapUnblockQA15 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; exact ⟨0, by norm_num⟩, by
  unfold claim0; intros; simp [WittVector.verschiebung_coeff_zero]⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; exact ⟨⟨⟨by norm_num, (by rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]; exact Nat.prime_two)⟩, ⟨0, by norm_num⟩⟩, ⟨⟨by norm_num, (by rw [show ⌊(3 : ℝ)⌋₊ = 3 by norm_num]; exact Nat.prime_three)⟩, ⟨0, by norm_num⟩⟩⟩, by
  unfold claim1; intros; rw [dite_eq_left (by rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]; exact Nat.prime_two), dite_eq_left (by rw [show ⌊(3 : ℝ)⌋₊ = 3 by norm_num]; exact Nat.prime_three)]; simp [WittVector.ghostComponent_apply, QAwitt, wittPolynomial_zero]⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; exact ⟨0, by norm_num⟩, by
  unfold claim2; intros; simp [WittVector.teichmuller_coeff_zero]⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; exact ⟨⟨⟨by norm_num, (by rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]; exact Nat.prime_two)⟩, ⟨0, by norm_num⟩⟩, ⟨⟨by norm_num, (by rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]; exact Nat.prime_two)⟩, ⟨0, by norm_num⟩⟩⟩, by
  unfold claim3; intros; rfl⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intros; exact ⟨⟨⟨by norm_num, (by rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]; exact Nat.prime_two)⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩, ⟨⟨by norm_num, (by rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]; exact Nat.prime_two)⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩⟩, by
  unfold claim4; intros; rfl⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intros; exact ⟨by norm_num, (by rw [show ⌊(5 : ℝ)⌋₊ = 5 by norm_num]; exact Nat.prime_five)⟩, by
  unfold claim5; intros; rename_i h; exact h.2⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; exact ⟨⟨by norm_num, (by rw [show ⌊(3 : ℝ)⌋₊ = 3 by norm_num]; exact Nat.prime_three)⟩, fun _ => ⟨by norm_num, (by rw [show ⌊(3 : ℝ)⌋₊ = 3 by norm_num]; exact Nat.prime_three)⟩⟩, by
  unfold claim6; intros; rename_i h; exact h.1⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intro x h e; have := Fact.mk x.1.2; rw [e, norm_zero] at h; exact zero_ne_one h, by
  unfold claim7; intros; rename_i x h; obtain ⟨p, x⟩ := x; have := Fact.mk p.2; have hx : x ≠ 0 := by rintro rfl; simp at h
  have e := Padic.norm_eq_zpow_neg_valuation hx; change ‖x‖ = 1 at h; rw [h] at e; have hp : (1 : ℝ) < p.1 := by exact_mod_cast p.2.one_lt
  have := (zpow_eq_one_iff_right₀ (by positivity) hp.ne').1 e.symm; change ((x.valuation : ℤ) : ℝ) = 0; simpa using this⟩
theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; intros; rename_i h; exact h, by
  unfold claim8; intros; positivity⟩
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; intros; rename_i h; exact ⟨⟨0, by norm_num⟩, h⟩, by
  unfold claim9; intros; simp [PadicInt.appr]⟩
theorem proof10 : obligation10 := ⟨by
  unfold meaningful10; intros; rename_i h; exact ⟨⟨1, by norm_num⟩, h⟩, by
  unfold claim10; intros; rename_i x h; obtain ⟨p, x⟩ := x; have := Fact.mk p.2; change ‖x‖ ≤ 1 at h; rw [show ⌊(1 : ℝ)⌋₊ = 1 by norm_num]; refine congrArg (Sigma.mk p) ?_
  change ((Ring.choose (QApint ⟨p, x⟩) 1 : ℤ_[p.1]) : ℚ_[p.1]) = x; rw [Ring.choose_one_right]; simp [QApint, h]⟩

end GapUnblockQA15.Proofs
