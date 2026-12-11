import GapDeviceWZ3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceWZ3.Proofs
open GapDeviceWZ3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨ψ, rfl, -⟩ := h; exact ⟨ψ, rfl⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨ψ, rfl, -⟩ := h; simp⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨ψ, rfl, -⟩ := h; simp⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; refine ⟨fun z hz => ⟨hz, (⟨0, by simp⟩ : ∃ k : ℕ, (k : ℝ) = 0)⟩, fun h => ⟨⟨0, fun n _ => by simpa using h n ⟨n, rfl⟩⟩, (⟨0, by simp⟩ : ∃ k : ℕ, (k : ℝ) = 0)⟩⟩, by
  unfold claim3; intro P _ s h; have h0 : sInf {n : ℕ | ∀ m : ℕ, n ≤ m → s n = s m} = 0 := Nat.sInf_eq_zero.mpr (Or.inl (fun m _ => by rw [h m ⟨m, rfl⟩]; simp)); rw [h0]; simp⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; positivity⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact ⟨ψ, rfl, Module.End.HasUnifEigenvector.hasUnifEigenvalue h⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact h.2⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; unfold XAt; split <;> simp⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; obtain ⟨ψ, rfl, -⟩ := h; exact ⟨ψ, rfl⟩⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i h; obtain ⟨ψ, rfl⟩ := h; simp only [XAt_coe]; exact ψ.opNorm_nonneg⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i h; obtain ⟨β, hβ, h⟩ := h; exact ⟨β, β, hβ, hβ, h⟩⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; assumption⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i h; obtain ⟨β, γ, h1, h2, h⟩ := h; exact ⟨γ, β, h2, h1, h.symm⟩⟩
theorem proof13 : obligation13 := ⟨by unfold meaningful13; intros; rename_i h; exact ⟨h, h⟩, by
  unfold claim13; intros; rfl⟩

theorem proof14 : obligation14 := ⟨by unfold meaningful14; intros; rename_i h; exact ⟨h, h⟩, by
  unfold claim14; intros; rfl⟩
theorem proof15 : obligation15 := ⟨by unfold meaningful15; intros; rename_i h; exact ⟨h, h⟩, by
  unfold claim15; intros; rfl⟩

theorem proof16 : obligation16 := ⟨by unfold meaningful16; intro x y hy z hz hc; exact ⟨⟨hz, hc, hy⟩, hz, hc, hy⟩, by
  unfold claim16; intros; rfl⟩
theorem proof17 : obligation17 := ⟨by unfold meaningful17; intros; simp_all, by
  unfold claim17; intros; rfl⟩

end GapDeviceWZ3.Proofs
