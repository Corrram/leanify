import GapUnblockJA75.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA75.Proofs
open GapUnblockJA75 Leanify.Types

open MvPowerSeries in
/-- The coefficients of `F(Y, X)`. -/
theorem coeff_swap {R : Type} [CommRing R] (f : MvPowerSeries (Fin 2) R) (m n : ℕ) :
    coeff (Finsupp.single 0 m + Finsupp.single 1 n) (f.subst ![(X 1 : MvPowerSeries (Fin 2) R), X 0]) = coeff (Finsupp.single 0 n + Finsupp.single 1 m) f := by
  have hd : ∀ d : Fin 2 →₀ ℕ, (d.prod fun s e => (![(X 1 : MvPowerSeries (Fin 2) R), X 0] s) ^ e) =
      monomial (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 0)) 1 := by
    intro d
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [X_pow_eq, monomial_mul_monomial, add_comm]
  rw [coeff_subst HasSubst.X_X, finsum_eq_single _ (Finsupp.single 0 n + Finsupp.single 1 m)]
  · rw [hd]; simp
  · intro d h
    rw [hd, coeff_monomial, ite_eq_right, smul_zero]
    intro e; apply h
    have h0 := DFunLike.congr_fun e 0; have h1 := DFunLike.congr_fun e 1
    simp at h0 h1
    ext i; fin_cases i <;> simp [h0, h1]
open MvPowerSeries in
/-- The coefficients of `F(X, 0)`. -/
theorem coeff_Xzero {R : Type} [CommRing R] (F : FormalGroup R) (n : ℕ) :
    coeff (Finsupp.single 0 n) F.toPowerSeries = F.Xzero.coeff n := by
  refine ((coeff_subst (a := ![(PowerSeries.X : PowerSeries R), 0]) HasSubst.X_zero F.toPowerSeries (Finsupp.single () n)).trans ?_).symm; symm
  rw [finsum_eq_single _ (Finsupp.single 0 n)]
  · rw [Finsupp.prod_single_index (by simp)]; change _ = _ • PowerSeries.coeff n _; simp [PowerSeries.coeff_X_pow]
  · intro d hd
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]; change _ • PowerSeries.coeff n _ = 0
    by_cases h : d 1 = 0
    · have hn : n ≠ d 0 := by rintro rfl; apply hd; ext i; fin_cases i <;> simp [h]
      simp [h, PowerSeries.coeff_X_pow, hn]
    · simp [h]
open MvPowerSeries in
/-- The coefficients of `F(0, X)`. -/
theorem coeff_zeroX {R : Type} [CommRing R] (F : FormalGroup R) (n : ℕ) :
    coeff (Finsupp.single 1 n) F.toPowerSeries = F.zeroX.coeff n := by
  refine ((coeff_subst (a := ![0, (PowerSeries.X : PowerSeries R)]) HasSubst.zero_X F.toPowerSeries (Finsupp.single () n)).trans ?_).symm; symm
  rw [finsum_eq_single _ (Finsupp.single 1 n)]
  · rw [Finsupp.prod_single_index (by simp)]; change _ = _ • PowerSeries.coeff n _; simp [PowerSeries.coeff_X_pow]
  · intro d hd
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]; change _ • PowerSeries.coeff n _ = 0
    by_cases h : d 0 = 0
    · have hn : n ≠ d 1 := by rintro rfl; apply hd; ext i; fin_cases i <;> simp [h]
      simp [h, PowerSeries.coeff_X_pow, hn]
    · simp [h]

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro m hm n hn _ _ _ _; exact ⟨⟨hn, hm⟩, hm, hn⟩, by
  unfold claim0; rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ R _ F hF
  rw [Nat.floor_natCast, Nat.floor_natCast]
  exact (congrArg (MvPowerSeries.coeff _) hF.comm).trans (coeff_swap _ m n)⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; rintro _ ⟨⟨n, rfl⟩, hn⟩ R _ F
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by exact_mod_cast le_trans zero_le_two hn); exact ⟨⟨0, by simp⟩, k, by simp⟩, by
  unfold claim1; rintro _ ⟨⟨n, rfl⟩, hn⟩ R _ F
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by exact_mod_cast le_trans zero_le_two hn)
  have hk : k ≠ 1 := by rintro rfl; norm_num at hn
  simp only [Int.cast_natCast, Nat.floor_natCast, Nat.floor_zero, Finsupp.single_zero, add_zero]
  rw [coeff_Xzero, F.Xzero_eq_X, PowerSeries.coeff_X, ite_eq_right hk]⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; rintro _ ⟨⟨n, rfl⟩, hn⟩ R _ F
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by exact_mod_cast le_trans zero_le_two hn); exact ⟨⟨k, by simp⟩, 0, by simp⟩, by
  unfold claim2; rintro _ ⟨⟨n, rfl⟩, hn⟩ R _ F
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by exact_mod_cast le_trans zero_le_two hn)
  have hk : k ≠ 1 := by rintro rfl; norm_num at hn
  simp only [Int.cast_natCast, Nat.floor_natCast, Nat.floor_zero, Finsupp.single_zero, zero_add]
  rw [coeff_zeroX, F.zeroX_eq_X, PowerSeries.coeff_X, ite_eq_right hk]⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _; change (FormalGroup.𝔾ₐ (R := R)).IsComm; infer_instance⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _; change (FormalGroup.𝔾ₘ (R := R)).IsComm; infer_instance⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intros; exact ⟨⟨1, by simp⟩, 1, by simp⟩, by
  unfold claim5; rintro R _ _ rfl
  rw [Nat.floor_one]; change MvPowerSeries.coeff _ (FormalGroup.𝔾ₘ (R := R)).toPowerSeries = 1
  have e : ∀ i : Fin 2, (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single i 1 := fun i h => by
    have h0 := DFunLike.congr_fun h 0; have h1 := DFunLike.congr_fun h 1; fin_cases i <;> simp at h0 h1
  simp [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, MvPowerSeries.coeff_monomial, e]⟩

end GapUnblockJA75.Proofs
