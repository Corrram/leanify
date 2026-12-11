import GapReopenedA3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReopenedA3.Proofs
open GapReopenedA3 Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; exact ⟨2, by norm_num⟩, by
  unfold claim0; intros; simp [two_nsmul]⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro _ _ _ z hz; obtain ⟨k, rfl⟩ := hz.1; have h0 : (0:ℤ) ≤ k := (by exact_mod_cast hz.2); exact ⟨⟨k.toNat + 1, by push_cast; rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]⟩, ⟨k.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]⟩⟩, by
  unfold claim1; intro _ _ y z hz; rw [Nat.floor_add_one hz.2, succ_nsmul]⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro x hx _ _ _; exact ⟨by obtain ⟨k, rfl⟩ := hx; exact ⟨-k, by push_cast; ring⟩, hx⟩, by
  unfold claim2; intro x hx _ _ z; obtain ⟨k, rfl⟩ := hx; simp [← Int.cast_neg, Int.floor_intCast, neg_zsmul]⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro x hx _ _ _; have hn : Leanify.Prelude.isInt (-x) := (by obtain ⟨k, rfl⟩ := hx; exact ⟨-k, by push_cast; ring⟩); exact ⟨⟨hn, hn⟩, hx, hx⟩, by
  unfold claim3; intro x hx _ _ z; obtain ⟨k, rfl⟩ := hx; simp [← Int.cast_neg, Int.floor_intCast, zpow_neg]⟩

theorem proof4 : obligation4 := ⟨by unfold meaningful4; intro x hx y hy _ _ _; have hs : Leanify.Prelude.isInt (x + y) := (by obtain ⟨k, rfl⟩ := hx; obtain ⟨l, rfl⟩ := hy; exact ⟨k + l, by push_cast; ring⟩); exact ⟨⟨hs, hs⟩, ⟨hx, hx⟩, hy, hy⟩, by
  unfold claim4; intro x hx y hy _ _ s; obtain ⟨k, rfl⟩ := hx; obtain ⟨l, rfl⟩ := hy; simp [← Int.cast_add, Int.floor_intCast, zpow_add]⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; subst_vars; rw [← div_eq_mul_inv]; exact oneLePart_div_leOnePart _⟩

end GapReopenedA3.Proofs
