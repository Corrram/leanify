import GapSortJF6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF6.Proofs
open GapSortJF6 Leanify.Types CategoryTheory

/- mapdisc -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; assumption, by
  unfold claim0; intros; rename_i f hf W _ hd; subst hd; replace hf : ∃ g : _ →+* _, ⇑g = f := hf; rw [dite_eq_left hf]; exact (WeierstrassCurve.map_Δ W _).trans (congrFun (Classical.choose_spec hf) _)⟩
/- mapelliptic -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; assumption, by
  unfold claim1; intros; rename_i f hf W _ _ h; have := h; replace hf : ∃ g : _ →+* _, ⇑g = f := hf; rw [dite_eq_left hf]; exact inferInstanceAs (WeierstrassCurve.IsElliptic _)⟩
/- affinepolynomial -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ W V h
  have c : ∀ i j, (W.toAffine.polynomial.coeff i).coeff j = (V.toAffine.polynomial.coeff i).coeff j := fun i j => congrArg (fun p => (p.coeff i).coeff j) h
  have h1 := c 1 1; have h3 := c 1 0; have h2 := c 0 2; have h4 := c 0 1; have h6 := c 0 0
  simp [WeierstrassCurve.Affine.polynomial, -map_pow, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow] at h1 h2 h3 h4 h6
  ext <;> assumption⟩

end GapSortJF6.Proofs
