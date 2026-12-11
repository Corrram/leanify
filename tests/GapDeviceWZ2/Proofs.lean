import GapDeviceWZ2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceWZ2.Proofs
open GapDeviceWZ2 Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro x hx _; exact ⟨(⟨0, by simp⟩ : ∃ k : ℤ, (k : ℝ) = 0), hx⟩, by
  unfold claim0; intro n hn; have h : 0 < ⌊n⌋₊ := Nat.floor_pos.mpr hn.2; simp [h]⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro x hx y hy; exact ⟨(⟨0, by simp⟩ : ∃ k : ℤ, (k : ℝ) = 0), hx, hy⟩, by
  unfold claim1; intro n hn x _; have h : 0 < ⌊n⌋₊ := Nat.floor_pos.mpr hn.2; simp [h]⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro R _ y h _; exact h, by
  unfold claim2; intros; rename_i h _; obtain ⟨ψ, rfl⟩ := h; simp only [XAt_coe]; exact Polynomial.mahlerMeasure_nonneg _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; assumption⟩
end GapDeviceWZ2.Proofs
