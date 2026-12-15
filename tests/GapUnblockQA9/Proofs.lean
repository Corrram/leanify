import GapUnblockQA9.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockQA9.Proofs
open GapUnblockQA9 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨q, _, rfl⟩ := h; exact ⟨q, trivial, rfl⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨q, _, rfl⟩ := h; exact ⟨q, trivial, rfl⟩⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨q, _, rfl⟩ := h; exact ⟨q, trivial, rfl⟩⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; rename_i h; exact Submonoid.subset_closure h, by
  unfold claim3; intros; rename_i a s hs; have h : s ∈ Submonoid.closure _ := Submonoid.subset_closure hs; refine (dite_eq_left h).trans ?_; refine congrArg (Sigma.mk _) ?_; change _ = Localization.mk a 1; rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]; exact ⟨1, by simp [mul_comm]⟩⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intros; rename_i h; rw [h.1, h.2], by
  unfold claim4; intros; rename_i h; rw [h.1, h.2, QAop_mk, map_mul]⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro T _ h x; have e : ringChar T = 2 := by
    unfold charOf at h; exact_mod_cast h
  exact ⟨⟨(by rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]; exact Nat.prime_two), by rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num, ← e]; exact ringChar.charP T⟩, by norm_num, by norm_num, by norm_num, rfl⟩⟩

end GapUnblockQA9.Proofs
