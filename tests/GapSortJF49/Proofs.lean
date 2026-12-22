import GapSortJF49.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF49.Proofs
open GapSortJF49 Leanify.Types CategoryTheory AlgebraicGeometry

/- extendrestrict -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; rename_i hf _ _; exact ⟨hf, fun _ => hf⟩, by
  unfold claim0; intro S _ R _ f hf F G h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨φ, rfl⟩ := hf; have hd : ∃ ψ : R →+* S, ⇑ψ = ⇑φ := ⟨φ, rfl⟩; have e1 : JFExtendFunctor (⇑φ) = ModuleCat.extendScalars.{0} hd.choose := dite_eq_left hd; have e2 : JFRestrictFunctor (⇑φ) = ModuleCat.restrictScalars.{0} hd.choose := dite_eq_left hd; rw [e1, e2]; exact ⟨ModuleCat.extendRestrictScalarsAdj _⟩⟩

end GapSortJF49.Proofs
