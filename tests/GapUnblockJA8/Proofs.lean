import GapUnblockJA8.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA8.Proofs
open GapUnblockJA8 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; rintro k _ _ K _ _ _ z ⟨φ, rfl⟩ s ⟨ψ, rfl, h⟩ t a; exact ⟨⟨φ, rfl⟩, ⟨⟨ψ, h⟩, rfl⟩⟩, by
  unfold claim0; rintro k _ _ K _ _ _ f ⟨φ, rfl⟩ v ⟨ψ, rfl, hψ⟩ x w rfl
  have h : (∃ w : NumberField.InfinitePlace K, ⇑w = ⇑ψ) ∧ ∃ χ : k →+* K, ⇑χ = ⇑φ := ⟨⟨⟨ψ, hψ⟩, rfl⟩, ⟨φ, rfl⟩⟩
  rw [dite_eq_left h, NumberField.InfinitePlace.comap_apply, congrFun h.2.choose_spec x]; exact congrFun h.1.choose_spec _⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro k _ _ K _ _ _ w - ⟨w, rfl, h⟩; exact ⟨w, rfl, h.isComplex⟩⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro k _ _ K _ _ _ w ⟨w, rfl, h⟩; exact ⟨w, rfl, h.isUnramified k⟩⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; rintro k _ _ K _ _ _ z ⟨ψ, rfl, h⟩ s -; exact ⟨⟨ψ, h⟩, rfl⟩, by
  unfold claim3; rintro k _ _ K _ _ _ v ⟨ψ, rfl, hψ⟩ w - hw
  have h : ∃ w : NumberField.InfinitePlace k, ⇑w = ⇑ψ := ⟨⟨ψ, hψ⟩, rfl⟩
  rw [dite_eq_left h] at hw
  obtain ⟨w₀, e, hl, -⟩ := hw; exact ⟨w₀, h.choose, e, h.choose_spec, hl⟩⟩

end GapUnblockJA8.Proofs
