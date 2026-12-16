import GapUnblockJA50.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA50.Proofs
open GapUnblockJA50 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro R _ M _ _ _ _ A _ _ f hl _ _ _; exact ⟨hl.mk' f, rfl⟩, by
  unfold claim0; rintro R _ M _ _ _ _ A _ _ f hl m n ⟨rfl, rfl⟩
  have h : ∃ φ : M →ₗ[R] A, ⇑φ = f := ⟨hl.mk' f, rfl⟩
  rw [dite_eq_left h, map_mul, SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply, congrFun h.choose_spec, congrFun h.choose_spec]⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro R _ M _ _ _ _ m n ⟨rfl, rfl⟩; exact (map_add _ m n).symm⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro R _ M _ _ _ y m rfl
  rw [map_mul]; exact (congrArg (· * _) (SymmetricAlgebra.algebraMapInv_ι m)).trans (zero_mul _)⟩

end GapUnblockJA50.Proofs
