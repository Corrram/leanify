import GapUnblockJA37.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA37.Proofs
open GapUnblockJA37 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro K _ _ _ _ x r h0
  have h1 : GenContFract.IntFractPair.stream x 1 = some (GenContFract.IntFractPair.of x⁻¹) := by
    have e : Int.fract x = x := Int.fract_eq_self.2 ⟨h0.1.le, h0.2⟩
    have h : (GenContFract.IntFractPair.of x).fr ≠ 0 := by change Int.fract x ≠ 0; rw [e]; exact h0.1.ne'
    rw [GenContFract.IntFractPair.stream_succ_of_some (p := GenContFract.IntFractPair.of x) rfl h]
    change some (GenContFract.IntFractPair.of (Int.fract x)⁻¹) = _; rw [e]
  exact ⟨⟨1, by norm_num⟩, by rw [Nat.floor_one, h1]; rfl⟩, by
  unfold claim0; rintro K _ _ _ _ x r h0 rfl
  have h1 : GenContFract.IntFractPair.stream x 1 = some (GenContFract.IntFractPair.of x⁻¹) := by
    have e : Int.fract x = x := Int.fract_eq_self.2 ⟨h0.1.le, h0.2⟩
    have h : (GenContFract.IntFractPair.of x).fr ≠ 0 := by change Int.fract x ≠ 0; rw [e]; exact h0.1.ne'
    rw [GenContFract.IntFractPair.stream_succ_of_some (p := GenContFract.IntFractPair.of x) rfl h]
    change some (GenContFract.IntFractPair.of (Int.fract x)⁻¹) = _; rw [e]
  rw [Nat.floor_one, h1]; exact GenContFract.IntFractPair.nth_stream_fr_nonneg_lt_one h1⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; exact ⟨⟨0, by norm_num⟩, by simp [GenContFract.IntFractPair.stream]⟩, by
  unfold claim1; rintro K _ _ _ _ x r h0 rfl
  rw [Nat.floor_zero]; exact Int.fract_eq_self.2 ⟨h0.1, h0.2⟩⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro _ _ ⟨z, rfl⟩ ⟨w, rfl⟩ h
  have h1 : z * w = 1 := GaussianInt.toComplex_injective (by simpa using h)
  have h2 : z.norm = 1 := by
    have := congrArg Zsqrtd.norm h1; rw [Zsqrtd.norm_mul, Zsqrtd.norm_one] at this
    exact Int.eq_one_of_mul_eq_one_right (GaussianInt.norm_nonneg z) this
  have h3 : ‖GaussianInt.toComplex z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm, h2]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro _ ⟨⟨z, rfl⟩, h⟩
  have h1 : ((z.norm : ℤ) : ℝ) < 1 := by
    rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (GaussianInt.toComplex z)]
  have h2 : z.norm = 0 := le_antisymm (by have : z.norm < 1 := by exact_mod_cast h1
                                          omega) (GaussianInt.norm_nonneg z)
  simp [(GaussianInt.norm_eq_zero.1 h2)]⟩

end GapUnblockJA37.Proofs
