import GapSpecial3.Article

/-! # Proofs of the definitions and the claims of `article.tex`

Each claim is a lemma of Mathlib about its function, read at the real or complex numbers.

* `definedK : wellDefinedK`: the notations `g` and `s` are well defined.
* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpecial3.Proofs
open GapSpecial3 Leanify

/-- A nonnegative integer is a natural number. -/
theorem nat_of {x : ℝ} (hi : Prelude.isInt x) (h0 : 0 ≤ x) : ∃ n : ℕ, x = n := by
  obtain ⟨k, rfl⟩ := hi
  have hk : (0 : ℤ) ≤ k := by exact_mod_cast h0
  exact ⟨k.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hk]⟩

/-- The cosine of the arctangent of a complex number other than `±i` is not zero: else the
tangent would be `0`, so the number would be `0`, whose arctangent is `0`. -/
theorem cos_arctan_ne_zero {z : ℂ} (h1 : z ≠ Complex.I) (h2 : z ≠ -Complex.I) :
    Complex.cos (Complex.arctan z) ≠ 0 := by
  intro hc
  have ht := Complex.tan_arctan h1 h2
  rw [Complex.tan_eq_sin_div_cos, hc, div_zero] at ht
  subst ht
  simp [Complex.arctan] at hc

theorem defined0 : wellDefined0 := trivial
theorem defined1 : wellDefined1 := trivial
theorem defined2 : wellDefined2 := trivial

theorem proof0 : obligation0 := ⟨trivial, by unfold claim0 n0; exact Real.goldenConj_neg⟩
theorem proof1 : obligation1 := ⟨trivial, by unfold claim1 n0; exact Real.goldenConj_sq⟩
theorem proof2 : obligation2 := ⟨trivial, fun _ => Real.posLog_nonneg⟩
theorem proof3 : obligation3 := ⟨trivial, Real.posLog_one⟩
theorem proof4 : obligation4 := ⟨fun _ => ⟨⟨Prelude.isInt_one, zero_le_one⟩, two_ne_zero⟩, fun x => by
  unfold Special.bernoulliFun
  rw [Nat.floor_one, bernoulliFun_one]⟩
theorem proof5 : obligation5 := ⟨trivial, fun _ hx => by
  unfold n1; exact Real.smoothTransition.zero_of_nonpos hx⟩
theorem proof6 : obligation6 := ⟨trivial, fun _ hx => by
  unfold n1; exact Real.smoothTransition.one_of_one_le hx⟩
theorem proof7 : obligation7 := ⟨trivial, fun _ _ h => Real.HolderConjugate.symm h⟩
theorem proof8 : obligation8 := ⟨trivial, fun x => liouvilleWith_one x⟩
theorem proof9 : obligation9 := ⟨fun _ h => ⟨h.1, h.2.le⟩, fun x h => by
  obtain ⟨n, rfl⟩ := nat_of h.1 h.2.le
  have hn : 0 < n := by exact_mod_cast h.2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Special.stirlingSeq, Nat.floor_natCast]
  exact Stirling.stirlingSeq'_pos m⟩
theorem proof10 : obligation10 := ⟨trivial, fun x h => by
  obtain ⟨n, rfl⟩ := nat_of h.1 h.2
  simp only [Special.wallis, Nat.floor_natCast]
  exact Real.Wallis.W_pos n⟩
theorem proof11 : obligation11 := ⟨trivial, fun _ hx => Real.sign_of_pos hx⟩
theorem proof12 : obligation12 := ⟨trivial, fun _ hx => Real.sign_of_neg hx⟩
theorem proof13 : obligation13 := ⟨trivial, fun z hz => by
  rw [Complex.cot_eq_cos_div_sin]
  exact div_mul_cancel₀ _ hz⟩
theorem proof14 : obligation14 := ⟨fun _ h => ⟨h, cos_arctan_ne_zero h.1 h.2⟩,
  fun _ h => Complex.tan_arctan h.1 h.2⟩
theorem proof15 : obligation15 := ⟨fun _ h =>
    ⟨⟨fun h' => h.2 (sub_eq_zero.mp h').symm, fun h' => h.1 (sub_eq_self.mp h')⟩, h⟩,
  fun s _ => completedRiemannZeta_one_sub s⟩
theorem proof16 : obligation16 := ⟨fun τ h => ⟨by show 0 < (τ + ((2 : ℝ) : ℂ)).im; simpa using h, h⟩,
  fun τ _ => by
  show jacobiTheta (τ + ((2 : ℝ) : ℂ)) = jacobiTheta τ
  rw [add_comm]
  push_cast
  exact jacobiTheta_two_add τ⟩
theorem proof17 : obligation17 := ⟨fun _ h =>
    ⟨by simp, h, by simp⟩,
  fun z h => by
  show Complex.sqrt z = Complex.exp (Complex.log z / ((2 : ℝ) : ℂ))
  rw [sqrt_eq_exp h]
  norm_num⟩

theorem proof18 : obligation18 := ⟨trivial, fun _ h => Complex.slitPlane_ne_zero h⟩
theorem proof19 : obligation19 := ⟨trivial, fun _ h => h⟩
theorem proof20 : obligation20 := ⟨fun y hy h => by
    have h' : (1 : ℝ) = -(2 * y) := Complex.ofReal_injective h
    linarith [Prelude.isNat.nonneg hy], by
  unfold claim20
  exact Complex.Gammaℝ_one⟩
theorem proof21 : obligation21 := ⟨⟨fun y hy h => by
    have h' : (1 : ℝ) = -y := Complex.ofReal_injective h
    linarith [Prelude.isNat.nonneg hy], fun h => Real.pi_ne_zero h⟩, by
  unfold claim21
  show Complex.Gammaℂ ((1 : ℝ) : ℂ) = ((1 / Real.pi : ℝ) : ℂ)
  rw [Complex.ofReal_one, Complex.Gammaℂ_one, Complex.ofReal_div, Complex.ofReal_one]⟩

theorem proof22 : obligation22 := ⟨fun y hy h => by
    have h' : (1 : ℝ) = -y := Complex.ofReal_injective h
    linarith [Prelude.isNat.nonneg hy], by
  unfold claim22 n2
  show Complex.digamma ((1 : ℝ) : ℂ) = ((-Real.eulerMascheroniConstant : ℝ) : ℂ)
  rw [Complex.ofReal_one, Complex.digamma_one, Complex.ofReal_neg]⟩
theorem proof23 : obligation23 := ⟨trivial, fun z => Complex.cpow_one z⟩

end GapSpecial3.Proofs
