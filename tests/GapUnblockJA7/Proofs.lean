import GapUnblockJA7.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA7.Proofs
open GapUnblockJA7 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; rintro K _ _ y ⟨φ, rfl⟩ z s; exact ⟨φ, rfl⟩, by
  unfold claim0; rintro K _ _ f ⟨φ, rfl⟩ v x rfl
  have h : ∃ ψ : K →+* ℂ, ⇑ψ = ⇑φ := ⟨φ, rfl⟩
  rw [dite_eq_left h, show h.choose = φ from DFunLike.coe_injective h.choose_spec]; rfl⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; rintro K _ _ y ⟨ψ, rfl, h⟩ z s; exact ⟨⟨ψ, h⟩, rfl⟩, by
  unfold claim1; rintro K _ _ v ⟨ψ, rfl, hψ⟩ f x rfl
  have h : ∃ w : NumberField.InfinitePlace K, ⇑w = ⇑ψ := ⟨⟨ψ, hψ⟩, rfl⟩
  rw [dite_eq_left h, ← congrFun h.choose_spec x]; exact NumberField.InfinitePlace.norm_embedding_eq _ _⟩

end GapUnblockJA7.Proofs
