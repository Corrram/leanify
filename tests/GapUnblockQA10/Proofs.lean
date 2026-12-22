import GapUnblockQA10.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockQA10.Proofs
open GapUnblockQA10 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact add_mul _ _ _⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; simp⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; simp⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; rename_i h; rw [h.2]; exact RatFunc.denom_ne_zero _, by
  unfold claim3; intros; rename_i h; rw [h.1, h.2]; simp [RatFunc.mk_eq_div, RatFunc.num_div_denom]⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; exact RatFunc.monic_denom _⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; rw [h]; simp⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; rename_i h; rw [h]; simp, by
  unfold claim6; intros; rename_i h; rw [h]; simp [RatFunc.eval]⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; simp⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rw [map_mul, map_mul, mul_comm]⟩
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; intros; rename_i h _ _ _; exact h, by
  unfold claim9; intros; rename_i f hf x z hz; obtain ⟨φ, rfl⟩ := hf; rw [hz]; have h : ∃ ψ : _ →* _, ⇑ψ = ⇑φ := ⟨φ, rfl⟩
  rw [dite_eq_left h, Abelianization.lift_apply_of]; exact congrFun h.choose_spec x⟩

end GapUnblockQA10.Proofs
