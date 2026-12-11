import GapSortS5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortS5.Proofs
open GapSortS5 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; simp [PowerSeries.coeff_monomial_same]⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p hp R _ f; simp [hp.2, PowerSeries.constantCoeff_expand]⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; rename_i f a n hn t ht; exact ⟨SNatOfInt hn.1 hn.2, SNatOfInt hn.1 hn.2⟩, by
  unfold claim2; intros; subst_vars; simp [PowerSeries.coeff_rescale]⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; simp [PowerSeries.constantCoeff_exp]⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; simp [PowerSeries.constantCoeff_log]⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; simp [PowerSeries.sin, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; simp [PowerSeries.cos, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rfl⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; simp [PowerSeries.invOneSubPow_zero]⟩
end GapSortS5.Proofs
