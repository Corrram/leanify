import GapSortJF50.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF50.Proofs
open GapSortJF50 Leanify.Types CategoryTheory AlgebraicGeometry

/- localcohomology -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro n hn R _ I J F G _ h; have hk : ∃ k : ℕ, (k : ℝ) = n := (by obtain ⟨⟨m, hm⟩, h0⟩ := hn; subst hm; exact ⟨m.toNat, by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast h0 : 0 ≤ m)⟩); exact ⟨⟨⟨I, rfl⟩, hk⟩, fun _ => ⟨⟨J, rfl⟩, hk⟩⟩, by
  unfold claim0; intro n hn R _ I J F G _ h; obtain ⟨h, rfl, rfl⟩ := h; have h1 : ∃ K : Ideal R, (K : Set R) = (I : Set R) := ⟨I, rfl⟩; have h2 : ∃ K : Ideal R, (K : Set R) = (J : Set R) := ⟨J, rfl⟩; rw [dite_eq_left h1, dite_eq_left h2]; refine ⟨localCohomology.isoOfSameRadical ?_ _⟩; rw [SetLike.coe_injective h1.choose_spec, SetLike.coe_injective h2.choose_spec]; have h := SetLike.coe_injective h; rwa [Ideal.span_eq, Ideal.span_eq] at h⟩

end GapSortJF50.Proofs
