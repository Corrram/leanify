import GapUnblockJA82.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA82.Proofs
open GapUnblockJA82 Leanify.Types

open UpperHalfPlane
theorem valueE (f : WLevelOneFormAt ℝ) {z : ℂ} (hz : 0 < z.im) : JAModularValueOf f z = (f.2 : UpperHalfPlane → ℂ) ⟨z, hz⟩ := dite_eq_left hz
/-- The normalized Eisenstein series of the definitions. -/
theorem eisensteinE {k : ℕ} (hk : 3 ≤ k) (he : Even k) {x : ℝ} (hx : (k : ℝ) = x) : JAModularEisensteinOf x = ⟨(k : ℤ), ModularForm.E hk⟩ := by
  have h : ∃ m : ℕ, (m : ℝ) = x ∧ 3 ≤ m ∧ Even m := ⟨k, hx, hk, he⟩
  refine (dite_eq_left h).trans ?_
  have key : ∀ (m : ℕ) (hm : 3 ≤ m), m = k → (⟨(m : ℤ), ModularForm.E hm⟩ : WLevelOneFormAt ℝ) = ⟨(k : ℤ), ModularForm.E hk⟩ := by
    rintro m hm rfl; rfl
  exact key _ _ (by exact_mod_cast h.choose_spec.1.trans hx.symm)

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro z hz _ _ _; exact ⟨hz, fun _ _ => ⟨hz, fun _ => hz⟩⟩, by
  unfold claim0; intro z hz g f a ha b hb
  rw [ha.trans (valueE f hz), hb.trans (valueE g hz)]; exact valueE ⟨f.1 + g.1, f.2.mul g.2⟩ hz⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro g f k hk m hm; rw [hk, hm]; exact Int.cast_add _ _⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro z hz n hn _ _; exact ⟨hz, fun _ => ⟨⟨hz, hn, hn⟩, hn⟩⟩, by
  unfold claim2; intro z hz n hn f a ha
  rw [ha.trans (valueE f hz)]; refine (valueE ⟨(⌊n⌋₊ : ℤ) * f.1, f.2.pow ⌊n⌋₊⟩ hz).trans ?_
  exact congrFun (ModularForm.coe_pow f.2 ⌊n⌋₊) _⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro _; exact ⟨0, by simp⟩, by
  unfold claim3; intro f; rw [Nat.floor_zero, Complex.ofReal_zero]; exact ModularForm.isCuspForm_iff_coeffZero_eq_zero f.2⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro z hz _ _ _; exact hz, by
  unfold claim4; rintro z hz ⟨k, f⟩ ⟨g, hf⟩ hk
  have hg : g = 0 := rank_zero_iff_forall_zero.1 (CuspForm.rank_eq_zero_of_weight_lt_twelve (by exact_mod_cast hk)) g
  have h0 : f = 0 := hf.symm.trans (by rw [hg]; exact map_zero _)
  refine (valueE _ hz).trans ?_; change f _ = _; rw [h0]; simp⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; rintro _ _ ⟨⟨n, rfl⟩, hn⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by exact_mod_cast le_trans zero_le_two hn)
  have hk : 2 ≤ k := by exact_mod_cast hn
  exact ⟨⟨2 * k, by push_cast; rfl, by omega, even_two_mul k⟩, fun _ => ⟨0, by simp⟩⟩, by
  unfold claim5; rintro _ _ ⟨⟨n, rfl⟩, hn⟩ hE
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by exact_mod_cast le_trans zero_le_two hn)
  have hk : 2 ≤ k := by exact_mod_cast hn
  obtain rfl := hE.trans (eisensteinE (k := 2 * k) (by omega) (even_two_mul k) (by push_cast; rfl))
  rw [Nat.floor_zero, Complex.ofReal_one]; exact EisensteinSeries.E_qExpansion_coeff_zero (by omega) (even_two_mul k)⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro _; exact ⟨⟨4, by norm_num, by norm_num, ⟨2, rfl⟩⟩, fun _ => ⟨1, by simp⟩⟩, by
  unfold claim6; intro E hE
  obtain rfl := hE.trans (eisensteinE (k := 4) (by norm_num) ⟨2, rfl⟩ (by norm_num))
  rw [Nat.floor_one]; refine ModularForm.E₄_qExpansion_coeff_one.trans (by norm_num)⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intro z hz _ _ _; exact ⟨hz, fun _ _ => ⟨hz, fun _ _ => ⟨hz, fun _ => ⟨⟨4, by norm_num, by norm_num, ⟨2, rfl⟩⟩, fun _ => ⟨6, by norm_num, by norm_num, ⟨3, rfl⟩⟩⟩⟩⟩⟩, by
  unfold claim7; rintro z hz F E a ha b hb d hd ⟨hE, hF⟩
  obtain rfl := hE.trans (eisensteinE (k := 4) (by norm_num) ⟨2, rfl⟩ (by norm_num)); obtain rfl := hF.trans (eisensteinE (k := 6) (by norm_num) ⟨3, rfl⟩ (by norm_num))
  rw [ha.trans (valueE _ hz), hb.trans (valueE _ hz), hd.trans (dite_eq_left hz), Leanify.Complex.powNat, Leanify.Complex.powNat,
    ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  norm_num; exact mul_div_cancel₀ (G₀ := ℂ) (b := 1728) _ (by norm_num)⟩

end GapUnblockJA82.Proofs
