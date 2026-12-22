import GapUnblockJA21.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA21.Proofs
open GapUnblockJA21 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro k _ R _ G _ f hf _ _ _ _ _; obtain ⟨φ, rfl⟩ := hf; exact ⟨φ.toAddMonoidHom, rfl⟩, by
  unfold claim0; rintro k _ R _ G _ _ ⟨F, rfl⟩ φ g a x rfl
  have h : ∃ ψ : k →+ R, ⇑ψ = ⇑F := ⟨F.toAddMonoidHom, rfl⟩
  rw [dite_eq_left h, MonoidAlgebra.liftNC_single, h.choose_spec]⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro k _ R _ G _ f hf _ _ _ _ _; obtain ⟨φ, rfl⟩ := hf; exact ⟨φ.toAddMonoidHom, rfl⟩, by
  unfold claim1; rintro k _ R _ M _ _ ⟨F, rfl⟩ φ g a x rfl
  have h : ∃ ψ : k →+ R, ⇑ψ = ⇑F := ⟨F.toAddMonoidHom, rfl⟩
  rw [dite_eq_left h, AddMonoidAlgebra.liftNC_single, h.choose_spec]; rfl⟩

end GapUnblockJA21.Proofs
