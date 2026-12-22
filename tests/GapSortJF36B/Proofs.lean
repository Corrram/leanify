import GapSortJF36B.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF36B.Proofs
open GapSortJF36B Leanify.Types CategoryTheory

/- differentials -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; show Leanify.Types.IsRingHom _; assumption, by
  unfold claim0; intro S _ R _ f hf X Y g h
  obtain ⟨hs, rfl⟩ := h
  have hx : ∃ φ : R →+* S, ⇑φ = f := hf
  rw [ModuleCat.mono_iff_injective]
  have : Subsingleton (JFDifferentialsOf f) := by
    rw [JFDifferentialsOf, dite_eq_left hx]
    let _ := hx.choose.toAlgebra
    have : Function.Surjective (algebraMap R S) := by
      show Function.Surjective hx.choose; rw [hx.choose_spec]; exact hs
    exact (KaehlerDifferential.subsingleton_of_surjective R S this)
  exact Function.injective_of_subsingleton _⟩

end GapSortJF36B.Proofs
