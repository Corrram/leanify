import GapCuratedQT2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCuratedQT2.Proofs
open GapCuratedQT2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; exact h.continuous⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; exact h _⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; exact h.contMDiffOn⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; exact h.contMDiffWithinAt⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro n hn; obtain ⟨h1, h0⟩ := hn; intros; rename_i h; obtain ⟨z, hz⟩ := h1; obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ z by rw [← hz] at h0; exact_mod_cast h0); exact ⟨k, by rw [← hz]; simp, h.of_le (by exact_mod_cast le_top)⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; exact h.mdifferentiable (by simp)⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; exact h _⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; exact h.mdifferentiableOn⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; exact h.mdifferentiableWithinAt⟩
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; intros; rename_i h; obtain ⟨φ, _, h⟩ := h; exact h.mdifferentiableAt, by
  unfold claim9; intros; rename_i h; obtain ⟨φ, e, h⟩ := h; funext v; rw [← e v]; exact congrArg _ (congrFun (congrArg DFunLike.coe h.mfderiv) _)⟩
theorem proof10 : obligation10 := ⟨by
  unfold meaningful10; intros; rename_i h; exact ⟨⟨h.mdifferentiableWithinAt, uniqueMDiffWithinAt_univ _⟩, h⟩, by
  unfold claim10; intros; simp only [mfderivWithin_univ]⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h; obtain ⟨φ, _, h⟩ := h; exact h.mdifferentiableAt⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i h; obtain ⟨φ, e, h⟩ := h; exact ⟨φ, e, h.hasMFDerivWithinAt⟩⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rename_i h1 _ h2 _ h3; rw [h3, h1, h2]; simp [writtenInExtChartAt, QTIn]⟩
theorem proof14 : obligation14 := ⟨by
  unfold meaningful14; intros; rename_i p _ h _; exact ⟨h.mdifferentiable (by simp) p, ⟨(h p).mfderivToContinuousLinearEquiv (by simp), rfl⟩⟩, by
  unfold claim14; intros; rename_i N _ _ _ _ f V L x u h; obtain ⟨hl, ⟨φ, e, hd⟩, rfl⟩ := h; rw [← e]; have hi : (mfderiv (QTModelOf _) (QTModelOf N) f x).IsInvertible := ⟨(hl x).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have key : φ (VectorField.mpullback (QTModelOf _) (QTModelOf N) f (fun y => QTIn N (V y)) x) = QTIn N (V (f x)) := by rw [← hd.mfderiv]; exact hi.self_apply_inverse _
  exact (congrArg QTModelledOn.iso ((congrArg φ (LinearIsometryEquiv.symm_apply_apply _ _)).trans key)).trans (LinearIsometryEquiv.apply_symm_apply _ _)⟩
theorem proof15 : obligation15 := ⟨by
  unfold meaningful15; intros; rename_i p _ h _; have hd := h.mdifferentiable (by simp) p; exact ⟨hd.mdifferentiableWithinAt, uniqueMDiffWithinAt_univ _, by rw [mfderivWithin_univ]; exact ⟨(h p).mfderivToContinuousLinearEquiv (by simp), rfl⟩⟩, by
  unfold claim15; intros; rename_i M _ _ _ _ N _ _ _ _ f V L x u h; obtain ⟨hl, ⟨φ, e, hd⟩, rfl⟩ := h; rw [← e]; have hi : (mfderiv (QTModelOf M) (QTModelOf N) f x).IsInvertible := ⟨(hl x).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have key : φ (VectorField.mpullback (QTModelOf M) (QTModelOf N) f (fun y => QTIn N (V y)) x) = QTIn N (V (f x)) := by rw [← hd.mfderiv]; exact hi.self_apply_inverse _
  have w : VectorField.mpullbackWithin (QTModelOf M) (QTModelOf N) f (fun y => QTIn N (V y)) Set.univ x = VectorField.mpullback (QTModelOf M) (QTModelOf N) f (fun y => QTIn N (V y)) x := congrFun VectorField.mpullbackWithin_univ x
  exact (congrArg QTModelledOn.iso ((congrArg φ (LinearIsometryEquiv.symm_apply_apply _ _)).trans ((congrArg φ w).trans key))).trans (LinearIsometryEquiv.apply_symm_apply _ _)⟩
theorem proof16 : obligation16 := ⟨by
  unfold meaningful16; intros; rename_i h; obtain ⟨φ, _, h⟩ := h; exact h.mdifferentiableAt, by
  unfold claim16; intros; rename_i h; obtain ⟨φ, e, h⟩ := h; rw [← e]; exact congrArg _ (congrFun (congrArg DFunLike.coe h.mfderiv) _)⟩
theorem proof17 : obligation17 := ⟨by
  unfold meaningful17; intros; rename_i h; exact ⟨⟨h.mdifferentiableWithinAt, uniqueMDiffWithinAt_univ _⟩, h⟩, by
  unfold claim17; intros; simp [tangentMapWithin, tangentMap]⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intros; rename_i h; exact h.isImmersion⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intros; rename_i h; exact h.isEmbedding.injective⟩

end GapCuratedQT2.Proofs
