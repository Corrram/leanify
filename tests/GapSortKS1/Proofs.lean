import GapSortKS1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortKS1.Proofs
open GapSortKS1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ X i m f hf hm; subst hf; subst hm; have := Classical.decEq X; simp [MvPowerSeries.coeff_X]⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ X a f h; subst h; simp⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ X a m f h; subst h; have := Classical.decEq X; simp⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ X p m f h; subst h; exact MvPolynomial.coeff_coe p m⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ X f h; exact PowerSeries.HasSubst.of_constantCoeff_zero h⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ X m f p h; subst h; have := Classical.decEq X; simp [MvPowerSeries.coeff_trunc']⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ X m f p h; subst h; have := Classical.decEq X; simp [MvPowerSeries.coeff_trunc]⟩
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intro R _ X _ m f p; exact ⟨0, by norm_num⟩, by
  unfold claim7; intro R _ X _ m f p h; subst h; simp [MvPowerSeries.coeff_truncTotal_eq_ite]⟩

theorem proof8 : obligation8 := ⟨by unfold meaningful8; intro R _ X f g; exact ⟨2, by norm_num⟩, by
  unfold claim8; intro R _ X f g h; subst h; have e : ⌊(2:ℝ)⌋₊ = 2 := (by norm_num); refine ⟨2, by norm_num, ?_⟩; rw [e]; exact MvPowerSeries.isHomogeneous_homogeneousComponent f 2⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro R _ X f g a h; subst h; show MvPowerSeries.constantCoeff (MvPowerSeries.rescale a f) = MvPowerSeries.constantCoeff f; rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_rescale]; simp⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro R _ X i h f hh hf; subst hh; subst hf; exact PowerSeries.toMvPowerSeries_X i⟩
theorem proof11 : obligation11 := ⟨by unfold meaningful11; intro R _ X f g; exact ⟨⟨2, by norm_num⟩, by norm_num⟩, by
  unfold claim11; intro R _ X f g h; subst h; simp⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro R _ X i f h; subst h; refine ⟨1, by norm_num, fun {d} hd => ?_⟩; have := Classical.decEq X; rw [MvPowerSeries.coeff_X] at hd; split_ifs at hd with e; exacts [by subst e; simp [Finsupp.weight_single], absurd rfl hd]⟩
theorem proof13 : obligation13 := ⟨by unfold meaningful13; intro K _ X f g h; exact h, by
  unfold claim13; intro K _ X f g hf hg; subst hg; simpa [MvPowerSeries.constantCoeff_inv] using hf⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro R _ X i a f g hf hg; subst hf; subst hg; simp⟩
end GapSortKS1.Proofs
