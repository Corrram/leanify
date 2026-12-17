import GapUnblockJA74.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA74.Proofs
open GapUnblockJA74 Leanify.Types

open HahnSeries
section
variable {R : Type} [CommRing R]
theorem deriv_coeff (f : LaurentSeries R) (n : ℤ) : (LaurentSeries.derivative R f).coeff n = (n + 1) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  rw [Nat.cast_one, Ring.choose_one_right, zsmul_eq_mul]; push_cast; rfl
/-- The derivative of `X^n f`. -/
theorem deriv_single (n : ℤ) (f : LaurentSeries R) : LaurentSeries.derivative R (single n 1 * f) =
    single n 1 * LaurentSeries.derivative R f + single (-1) (n : R) * (single n 1 * f) := by
  ext k
  rw [coeff_add, deriv_coeff, coeff_single_mul, coeff_single_mul, coeff_single_mul, coeff_single_mul, deriv_coeff]
  rw [show k + 1 - n = k - n + 1 by ring, show k - -1 - n = k - n + 1 by ring]; push_cast; ring
theorem deriv_coe (p : PowerSeries R) : LaurentSeries.derivative R (ofPowerSeries ℤ R p) = ofPowerSeries ℤ R (PowerSeries.derivative p) := by
  ext k
  rw [deriv_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_trichotomy k (-1) with h | rfl | h
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), mul_zero]
  · simp
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), PowerSeries.coeff_derivative, mul_comm]; simp; rfl
/-- The product rule. -/
theorem deriv_mul (f g : LaurentSeries R) : LaurentSeries.derivative R (f * g) = LaurentSeries.derivative R f * g + f * LaurentSeries.derivative R g := by
  obtain ⟨a, p, rfl⟩ : ∃ (a : ℤ) (p : PowerSeries R), f = single a 1 * ofPowerSeries ℤ R p := ⟨_, _, f.single_order_mul_powerSeriesPart.symm⟩
  obtain ⟨b, q, rfl⟩ : ∃ (b : ℤ) (q : PowerSeries R), g = single b 1 * ofPowerSeries ℤ R q := ⟨_, _, g.single_order_mul_powerSeriesPart.symm⟩
  have e : single a (1 : R) * ofPowerSeries ℤ R p * (single b 1 * ofPowerSeries ℤ R q) = single (a + b) 1 * ofPowerSeries ℤ R (p * q) := by
    rw [map_mul, show single (a + b) (1 : R) = single a 1 * single b 1 by rw [single_mul_single, mul_one]]; ring
  have e2 : single (-1 : ℤ) ((a + b : ℤ) : R) = single (-1) (a : R) + single (-1) (b : R) := by rw [← single_add]; push_cast; rfl
  rw [e, deriv_single, deriv_single, deriv_single, deriv_coe, deriv_coe, deriv_coe, Derivation.leibniz, e2,
    show single (a + b) (1 : R) = single a 1 * single b 1 by rw [single_mul_single, mul_one]]
  simp only [smul_eq_mul, map_mul, map_add]; ring
end

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; exact ⟨-1, by simp⟩, by
  unfold claim0; rintro R _ f _ rfl
  have : ⌊(-1 : ℝ)⌋ = -1 := by simpa using Int.floor_intCast (R := ℝ) (-1)
  rw [this]; exact (deriv_coeff f (-1)).trans (by simp)⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro R _ f g _ _ ⟨rfl, rfl⟩; exact deriv_mul f g⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; exact ⟨2, by simp⟩, by
  unfold claim2; rintro R _ f _ _ ⟨rfl, rfl⟩
  rw [show ⌊(2 : ℝ)⌋₊ = 1 + 1 by simp]
  refine (LaurentSeries.hasseDeriv_comp 1 1 f).trans ?_
  rw [show Nat.choose (1 + 1) 1 = 2 from rfl, two_smul]⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro R _ _ _ s hs t ht _ _
  exact ⟨⟨hs, fun _ => ht⟩, fun _ => by obtain ⟨a, rfl⟩ := hs; obtain ⟨b, rfl⟩ := ht; exact ⟨a + b, by push_cast; rfl⟩⟩, by
  unfold claim3; rintro R _ a b _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _ _ ⟨rfl, rfl⟩
  rw [← Int.cast_add]; simp only [Int.floor_intCast]; exact single_mul_single⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro K _ f hf g hg _; exact ⟨hf, fun _ _ => ⟨hg, fun _ => mul_ne_zero hf hg⟩⟩, by
  unfold claim4; rintro K _ f hf g hg _ rfl _ rfl
  rw [← Int.cast_add]; exact congrArg _ (order_mul hf hg).symm⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro K _ f hf _; exact hf, by
  unfold claim5; rintro K _ f hf _ rfl hn
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ order f by exact_mod_cast hn)
  exact ⟨_, (LaurentSeries.X_order_mul_powerSeriesPart hk.symm).symm⟩⟩

end GapUnblockJA74.Proofs
