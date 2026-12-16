import GapSortJF40B.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF40B.Proofs
open GapSortJF40B Leanify.Types CategoryTheory

/- changealong -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro S _ R _ f hf; intros; exact ⟨hf, fun _ => ⟨hf, fun _ => hf⟩⟩, by
  unfold claim0; intro S _ R _ f hf W V C D A B h; obtain ⟨rfl, hD, hA, hB⟩ := h; have hx : ∃ φ : R →+* S, ⇑φ = f := hf
  rw [dite_eq_left hx] at hD hA hB; subst hD hA hB; exact (WeierstrassCurve.map_variableChange _ _ _).symm⟩

end GapSortJF40B.Proofs
