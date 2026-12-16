import GapSortJF5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF5.Proofs
open GapSortJF5 Leanify.Types CategoryTheory

/- prepsi -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; exact ⟨2, by norm_num⟩, by
  unfold claim0; intro R _ W p x h; subst h; simp [WeierstrassCurve.preΨ_two]⟩
/- psisq -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; rename_i hn _; obtain ⟨m, rfl⟩ := hn; exact ⟨⟨-m, by push_cast; rfl⟩, m, rfl⟩, by
  unfold claim1; intros; rename_i hn _; obtain ⟨m, rfl⟩ := hn; simp only [← Int.cast_neg, Int.floor_intCast]; exact WeierstrassCurve.ΨSq_neg _ _⟩
/- phineg -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; rename_i hn _; obtain ⟨m, rfl⟩ := hn; exact ⟨⟨-m, by push_cast; rfl⟩, m, rfl⟩, by
  unfold claim2; intros; rename_i hn _; obtain ⟨m, rfl⟩ := hn; simp only [← Int.cast_neg, Int.floor_intCast]; exact WeierstrassCurve.Φ_neg _ _⟩
/- phimonic -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; assumption, by
  unfold claim3; intro R _ W n _ _; rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  · exact WeierstrassCurve.leadingCoeff_Φ _ _⟩
/- psitwo -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; exact ⟨⟨⟨2, by norm_num⟩, 2, by norm_num⟩, fun _ => ⟨Or.inl rfl, Or.inl rfl⟩⟩, by
  unfold claim4; intro R _ W V h; have e : ⌊(2:ℝ)⌋ = 2 := by norm_num
  simp only [e, WeierstrassCurve.ψ_two, WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.polynomialY] at h
  have := congrArg (fun p => (p.coeff 0).coeff 1) h
  simpa [Polynomial.coeff_C] using this⟩
/- goodminimal -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; exact h.toIsMinimal⟩
/- minimalintegral -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; have := h; exact inferInstanceAs (WeierstrassCurve.IsIntegral _ _)⟩
/- multadd -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; exact h.not_hasAdditiveReduction⟩
/- addbad -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; exact h.not_hasGoodReduction⟩
/- integralmodel -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i h; obtain ⟨h, rfl⟩ := h; have := h; simp only [dite_eq_left h]; exact WeierstrassCurve.baseChange_integralModel_eq _ _⟩

end GapSortJF5.Proofs
