import GapUnblockJA63.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA63.Proofs
open GapUnblockJA63 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro V _ _ i x hx y hy _; exact ⟨⟨hy, hx⟩, fun _ _ => ⟨hx, hy⟩⟩, by
  unfold claim0; rintro V _ _ i x hx y hy _ rfl _ rfl h
  have : Fact (Module.finrank ℝ V = 2) := ⟨i.dim⟩
  change (i.orientation.oangle y x).toReal = -(i.orientation.oangle x y).toReal
  rw [i.orientation.oangle_rev x y]; refine Real.Angle.toReal_neg_eq_neg_toReal_iff.2 fun e => h ?_
  change (i.orientation.oangle x y).toReal = _; rw [e, Real.Angle.toReal_pi]⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro V _ _ i x hx t _ f hf
  have : Fact (Module.finrank ℝ V = 2) := ⟨i.dim⟩
  refine ⟨?_, hx⟩; rw [hf]; exact (map_ne_zero_iff _ (i.orientation.rotation t).injective).2 hx, by
  unfold claim1; intro V _ _ i x hx t ht f hf
  have : Fact (Module.finrank ℝ V = 2) := ⟨i.dim⟩
  rw [hf]; change (i.orientation.oangle x (i.orientation.rotation t x)).toReal = t
  rw [i.orientation.oangle_rotation_self_right hx]; exact Real.Angle.toReal_coe_eq_self_iff.2 ht⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro V _ _ i s t f hf g hg h hh x
  have : Fact (Module.finrank ℝ V = 2) := ⟨i.dim⟩
  rw [hf, hg, hh, Real.Angle.coe_add]; exact i.orientation.rotation_rotation s t x⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro V _ _ i J hJ x
  have : Fact (Module.finrank ℝ V = 2) := ⟨i.dim⟩
  rw [hJ, hJ]; exact i.orientation.rightAngleRotation_rightAngleRotation x⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intros; exact two_ne_zero, by
  unfold claim4; intro V _ _ i J hJ f hf
  have : Fact (Module.finrank ℝ V = 2) := ⟨i.dim⟩
  funext x; rw [hJ, hf]; change i.orientation.rightAngleRotation x = i.orientation.rotation _ x
  rw [i.orientation.rotation_pi_div_two]⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro V _ _ i J hJ B hB x y
  have : Fact (Module.finrank ℝ V = 2) := ⟨i.dim⟩
  rw [hJ, hB]; exact (i.orientation.inner_rightAngleRotation_left x y).symm⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro V _ _ i x hx y hy _; exact ⟨hy, hx⟩, by
  unfold claim6; rintro V _ _ i x hx y hy _ rfl B hB
  have : Fact (Module.finrank ℝ V = 2) := ⟨i.dim⟩
  rw [hB, Real.Angle.sin_toReal]; change i.orientation.areaForm x y = _ * Real.Angle.sin (i.orientation.oangle x y)
  have h : ‖x‖ * ‖y‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy)
  rw [Orientation.oangle, Real.Angle.sin_coe, Complex.sin_arg, i.orientation.norm_kahler, mul_div_cancel₀ _ h, i.orientation.kahler_apply_apply]
  simp⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro V _ _ i H hH B hB x y
  have : Fact (Module.finrank ℝ V = 2) := ⟨i.dim⟩
  rw [hH, hB]; refine (i.orientation.kahler_apply_apply x y).trans ?_; rw [Complex.real_smul, mul_comm]; rfl⟩

end GapUnblockJA63.Proofs
