import GapSortJF71.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF71.Proofs
open GapSortJF71 Leanify.Types CategoryTheory AlgebraicGeometry

/- restrictcoextend -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; rename_i hf _ _; exact ⟨hf, fun _ => hf⟩, by
  unfold claim0; intro S _ R _ f hf F G h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨φ, rfl⟩ := hf; have hd : ∃ ψ : R →+* S, ⇑ψ = ⇑φ := ⟨φ, rfl⟩; have e1 : JFRestrictFunctor (⇑φ) = ModuleCat.restrictScalars.{0} hd.choose := dite_eq_left hd; have e2 : JFCoextendFunctor (⇑φ) = ModuleCat.coextendScalars.{0} hd.choose := dite_eq_left hd; rw [e1, e2]; exact ⟨ModuleCat.restrictCoextendScalarsAdj _⟩⟩
/- restrictequiv -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; assumption, by
  unfold claim1; intro S _ R _ f hf F G h; obtain ⟨hb, rfl⟩ := h; obtain ⟨φ, rfl⟩ := hf; have hd : ∃ ψ : R →+* S, ⇑ψ = ⇑φ := ⟨φ, rfl⟩; have e1 : JFRestrictFunctor (⇑φ) = ModuleCat.restrictScalars.{0} hd.choose := dite_eq_left hd; rw [e1]; exact ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (RingEquiv.ofBijective hd.choose (by rw [hd.choose_spec]; exact hb))⟩

end GapSortJF71.Proofs
