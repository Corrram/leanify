import GapDeviceWZ5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceWZ5.Proofs
open GapDeviceWZ5 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h x; obtain ⟨β, rfl⟩ := h; simp⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨β, rfl, h⟩ := h; exact ⟨β, rfl, h.isRefl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨β, rfl, h⟩ := h; exact ⟨β, rfl, h.isRefl⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h u; obtain ⟨β, rfl, h⟩ := h; exact h u⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; obtain ⟨β, rfl, h⟩ := h; exact ⟨β, rfl, h.2⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; obtain ⟨β, rfl, h⟩ := h; exact ⟨β, rfl, h.1⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; obtain ⟨β, rfl, h⟩ := h; exact h⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h i j hij; obtain ⟨β, rfl, h⟩ := h; exact h hij⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h x y; obtain ⟨β, rfl, h⟩ := h; exact h x y⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i h x y; obtain ⟨β, rfl, γ, rfl, h⟩ := h; exact h x y⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i h x; obtain ⟨β, rfl, h⟩ := h; exact h.isNonneg.nonneg x⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h x; obtain ⟨β, rfl, C, hC, hB⟩ := h; have h1 := hB x; have h0 : 0 ≤ C * ‖x‖ * ‖x‖ := (by positivity); exact h0.trans h1⟩

theorem proof12 : obligation12 := ⟨by unfold meaningful12; trivial, by
  unfold claim12; intros; rename_i h; rw [dite_eq_left h]; exact Submodule.zero_mem _⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rename_i h; obtain ⟨φ, rfl⟩ := h; exact ⟨φ.toMultilinearMap, rfl⟩⟩

theorem proof14 : obligation14 := ⟨by unfold meaningful14; trivial, by
  unfold claim14; intros; rename_i h; rw [dite_eq_left h]; exact ⟨_, rfl⟩⟩
theorem proof15 : obligation15 := ⟨by unfold meaningful15; trivial, by
  unfold claim15; intros; rename_i h; obtain ⟨φ, rfl⟩ := h; rw [XAt_coe]; exact norm_nonneg _⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; rename_i h; obtain ⟨φ, rfl⟩ := h; simp⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; rename_i x h; obtain ⟨⟨φ, rfl, h⟩, h0⟩ := h; exact h _ h0⟩

end GapDeviceWZ5.Proofs
