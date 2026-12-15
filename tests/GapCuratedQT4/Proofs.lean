import GapCuratedQT4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCuratedQT4.Proofs
open GapCuratedQT4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; rw [show _ = fun x => _ * x from funext h]; exact contMDiff_mul_left⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; rw [show _ = fun x => _ + x from funext h]; exact contMDiff_add_left⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; rw [show _ = fun x => _ * x from funext h]; exact contMDiff_mul_left⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i G _ _ _ _ _ _ v
  have h : mulInvariantVectorField (I := QTModelOf G) (G := G) (QTIn G v) 1 = QTIn G v := by
    unfold mulInvariantVectorField; rw [show (fun x : G => 1 * x) = id from funext one_mul, mfderiv_id]; rfl
  exact (congrArg QTModelledOn.iso h).trans (LinearIsometryEquiv.apply_symm_apply _ _)⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; erw [GroupLieAlgebra.bracket_def, VectorField.mlieBracket_self]; exact map_zero _⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; exact (QTRiemannianMetricOf.metric).symm _ _ _⟩

end GapCuratedQT4.Proofs
