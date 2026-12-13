import GapDeviceX2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceX2.Proofs
open GapDeviceX2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact h.bijective⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨a, b, rfl, rfl, h⟩ := h; exact ⟨b, a, rfl, rfl, h.symm⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨a, b, rfl, rfl, h⟩ := h; exact ⟨a, b, rfl, rfl, h.homotopic⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i n hn r hr; obtain ⟨⟨k, rfl⟩, h0⟩ := hn; subst hr; have hk : (0 : ℤ) ≤ k := (by exact_mod_cast h0); lift k to ℕ using hk; simp only [Int.cast_natCast, Nat.floor_natCast]; exact_mod_cast rothNumberNat_le k⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; subst_vars; positivity⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; subst_vars; obtain ⟨ψ, rfl⟩ := ‹IsRingHom _›; simp only [XAt_coe]; exact Polynomial.eval₂_add ψ _⟩

theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; exact ⟨‹_›, ‹_›⟩, by
  unfold claim6; intros; subst_vars; exact map_one (Algebra.norm _)⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intros; exact ⟨‹_›, ‹_›⟩, by
  unfold claim7; intros; subst_vars; exact map_zero (Algebra.trace _ _)⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; subst_vars; exact map_zero (CoalgebraStruct.counit (R := _) (A := _))⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; subst_vars; exact map_zero (HopfAlgebraStruct.antipode _ (A := _))⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i T hT; obtain ⟨ψ, rfl⟩ : ∃ ψ : _ →ₗ[_] _, ⇑ψ = T := ⟨IsLinearMap.mk' T hT, rfl⟩; simp only [XAt_coe]; exact LinearMap.charpoly_monic ψ⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i hS hT x; obtain ⟨ψ, rfl, h⟩ := hT; rw [hS]; simp only [XAt_coe]; exact h.inverse_apply_self x⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rfl⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rfl⟩

theorem proof14 : obligation14 := ⟨by unfold meaningful14; intros; rename_i n hn s hs; obtain ⟨⟨k, rfl⟩, h0⟩ := hn; lift k to ℕ using (by exact_mod_cast h0); exact ⟨k, by simp⟩, by
  unfold claim14; intros; rename_i x n hn s hs; obtain ⟨⟨k, rfl⟩, h0⟩ := hn; subst hs; lift k to ℕ using (by exact_mod_cast h0); simp only [Int.cast_natCast, Nat.floor_natCast]; exact le_partialSups (fun j : ℕ => x (j : ℝ)) k⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; rfl⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; subst_vars; positivity⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; subst_vars; exact RCLike.normSq_nonneg _⟩

end GapDeviceX2.Proofs
