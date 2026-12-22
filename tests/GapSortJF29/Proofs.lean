import GapSortJF29.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF29.Proofs
open GapSortJF29 Leanify.Types CategoryTheory

/- xderivative -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; simp, by
  unfold claim0; intro R _ W V h
  have e := congrArg (Polynomial.evalEval 0 0) h
  simpa [WeierstrassCurve.Affine.evalEval_polynomialX_zero] using e⟩
/- yderivative -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; simp, by
  unfold claim1; intro R _ W V h
  have e := congrArg (Polynomial.evalEval 0 0) h
  simpa [WeierstrassCurve.Affine.evalEval_polynomialY_zero] using e⟩
/- negation -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ W V h
  have e := WeierstrassCurve.Affine.Y_sub_negPolynomial (W' := W); have f := WeierstrassCurve.Affine.Y_sub_negPolynomial (W' := V)
  exact e.symm.trans ((congrArg _ h).trans f)⟩
/- phineg -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro n hn R _ W; obtain ⟨m, rfl⟩ := hn; exact ⟨⟨-m, by push_cast; rfl⟩, m, rfl⟩, by
  unfold claim3; intro n hn R _ W; obtain ⟨m, rfl⟩ := hn
  simp only [← Int.cast_neg, Int.floor_intCast]; exact WeierstrassCurve.φ_neg _ _⟩
/- threenonzero -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ W h; have := h; exact (inferInstance : W.IsCharThreeNF)⟩
/- threeshort -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ W h; have := h; exact (inferInstance : W.IsCharThreeNF)⟩
/- threenottwo -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ W h; have := h; exact (inferInstance : W.IsCharNeTwoNF)⟩
/- twozero -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ W h; have := h; exact (inferInstance : W.IsCharTwoNF)⟩
/- twothree -/
theorem proof8 : obligation8 := ⟨by unfold meaningful8; intros; simp, by
  unfold claim8; intro R _ W h; have := h
  rcases h with h | h
  · right; simp
  · left; simp⟩
/- jzero -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro R _ j h; subst h; have := WeierstrassCurve.ofJ0_Δ R; unfold WeierstrassCurve.ofJ0 at this; rw [this]; ring⟩
/- jtwelve -/
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro R _ j h; subst h; have := WeierstrassCurve.ofJ1728_Δ R; unfold WeierstrassCurve.ofJ1728 at this; rw [this]; ring⟩
/- jother -/
theorem proof11 : obligation11 := ⟨by unfold meaningful11; intros; simp, by
  unfold claim11; intro R _ j; have := WeierstrassCurve.ofJNe0Or1728_c₄ j; unfold WeierstrassCurve.ofJNe0Or1728 at this; simpa using this⟩
/- standardelliptic -/
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro K _ j; classical exact (inferInstance : (WeierstrassCurve.ofJ j).IsElliptic)⟩
/- standardj -/
theorem proof13 : obligation13 := ⟨by unfold meaningful13; intro K _ j; classical exact (inferInstance : (WeierstrassCurve.ofJ j).IsElliptic), by
  unfold claim13; intro K _ j; classical
  exact (dite_eq_left (inferInstance : (WeierstrassCurve.ofJ j).IsElliptic)).trans (WeierstrassCurve.ofJ_j j)⟩

end GapSortJF29.Proofs
