import GapSortJF70.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF70.Proofs
open GapSortJF70 Leanify.Types CategoryTheory AlgebraicGeometry

/- algrestrictequiv -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; assumption, by
  unfold claim0; intro S _ R _ f hf F h; obtain ⟨hb, rfl⟩ := h; obtain ⟨φ, rfl⟩ := hf; have hd : ∃ ψ : R →+* S, ⇑ψ = ⇑φ := ⟨φ, rfl⟩; have e1 : JFAlgRestrictFunctor (⇑φ) = AlgCat.restrictScalars.{0} hd.choose := dite_eq_left hd; rw [e1]; exact (AlgCat.restrictScalarsEquivalenceOfRingEquiv (RingEquiv.ofBijective hd.choose (by rw [hd.choose_spec]; exact hb))).isEquivalence_functor⟩

end GapSortJF70.Proofs
