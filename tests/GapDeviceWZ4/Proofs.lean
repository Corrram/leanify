import GapDeviceWZ4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceWZ4.Proofs
open GapDeviceWZ4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; assumption⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; assumption⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro K _ y hy z s h; exact ⟨⟨hy, h⟩, hy, h⟩, by
  unfold claim2; intros; rfl⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro R _ y hy z h; exact ⟨⟨hy, h⟩, hy, h⟩, by
  unfold claim3; intros; rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; subst_vars; exact_mod_cast MeasureTheory.Measure.modularCharacterFun_pos _⟩
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intro _ _ _ z hz; exact ⟨hz, (⟨0, by simp⟩ : ∃ k : ℕ, (k : ℝ) = 0)⟩, by
  unfold claim5; intro P _ s h; exact ⟨0, fun n _ => by simpa using h n ⟨n, rfl⟩⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; obtain ⟨ψ, rfl⟩ := h; exact map_zero ψ⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h x; obtain ⟨ψ, rfl⟩ := h; exact apply_nonneg ψ x⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; obtain ⟨ψ, rfl⟩ := h; exact ⟨1, fun u w => by simpa using map_mul_le_mul ψ u w⟩⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i h; obtain ⟨ψ, rfl, -⟩ := h; exact ⟨ψ, rfl⟩⟩

end GapDeviceWZ4.Proofs
