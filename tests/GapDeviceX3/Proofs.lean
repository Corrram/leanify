import GapDeviceX3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceX3.Proofs
open GapDeviceX3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; obtain ⟨ψ, rfl⟩ := ‹IsRingHom _›; exact ⟨ψ, rfl, ψ.isIntegralElem_map⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; assumption⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rw [Matrix.scalar_apply]; exact Matrix.isDiag_diagonal _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h x; obtain ⟨ψ, rfl, h⟩ := h; exact h.norm_map⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h x; obtain ⟨ψ, rfl, h⟩ := h; exact h.inner_nonneg_left x⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h x; obtain ⟨ψ, rfl, h⟩ := h; exact LinearMap.congr_fun h.isIdempotentElem x⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; subst_vars; rw [Polynomial.monomial_one_right_eq_X_pow]; exact Polynomial.monic_X_pow _⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i n hn hp; exact (Polynomial.monic_expand_iff (Nat.floor_pos.mpr hn.2)).mpr hp⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i hp; exact Eq.trans (Polynomial.leadingCoeff_taylor _ _) hp⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i hp; simp only [Nat.floor_zero, Polynomial.hasseDeriv_zero']; exact hp⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i hp; obtain ⟨ψ, rfl⟩ := ‹IsRingHom _›; simp only [XAt_coe]; exact hp.map ψ⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h x y; obtain ⟨ψ, rfl⟩ := h; exact LieHom.map_lie ψ x y⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact ⟨ψ, rfl, h.flat⟩⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact h.injective⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; rename_i hf h; obtain ⟨ψ, rfl⟩ := hf; exact ⟨ψ, rfl, RingHom.FormallyUnramified.of_surjective h⟩⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact ⟨ψ, rfl, RingHom.QuasiFinite.of_finite h⟩⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact ⟨ψ, rfl, ContinuousLinearMap.HasLeftInverse.of_isInvertible h⟩⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact h.surjective⟩

end GapDeviceX3.Proofs
