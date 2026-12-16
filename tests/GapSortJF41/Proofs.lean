import GapSortJF41.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF41.Proofs
open GapSortJF41 Leanify.Types CategoryTheory

/- nfnottwo -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro R _ W V C u h; exact IsUnit.of_mul_eq_one u h, by
  unfold claim0; intro R _ W V C u h; have h2 : IsUnit (2 : R) := IsUnit.of_mul_eq_one u h.1; obtain rfl := h.2; rw [dite_eq_left h2]; exact @WeierstrassCurve.toCharNeTwoNF_spec R _ W h2.invertible⟩
/- nfshort -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro R _ W V C u h; have h2 : IsUnit (2 : R) ∧ IsUnit (3 : R) := ⟨IsUnit.of_mul_eq_one (3 * u) (by linear_combination h), IsUnit.of_mul_eq_one (2 * u) (by linear_combination h)⟩; exact h2, by
  unfold claim1; intro R _ W V C u h; have h2 : IsUnit (2 : R) ∧ IsUnit (3 : R) := ⟨IsUnit.of_mul_eq_one (3 * u) (by linear_combination h.1), IsUnit.of_mul_eq_one (2 * u) (by linear_combination h.1)⟩; obtain rfl := h.2; rw [dite_eq_left h2]; exact @WeierstrassCurve.toShortNF_spec R _ W h2.1.invertible h2.2.invertible⟩
/- nfthree -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro R _ hc; intros; exact ringChar.of_eq (by unfold charOf at hc; exact_mod_cast hc), by
  unfold claim2; intro R _ hc W C h; have : CharP R 3 := ringChar.of_eq (by unfold charOf at hc; exact_mod_cast hc); subst h; rw [dite_eq_left this]; exact WeierstrassCurve.toCharThreeNF_spec W⟩
/- nftwo -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ hc W C h; have : CharP R 2 := ringChar.of_eq (by unfold charOf at hc; exact_mod_cast hc); subst h; classical exact WeierstrassCurve.toCharTwoNF_spec W⟩

end GapSortJF41.Proofs
