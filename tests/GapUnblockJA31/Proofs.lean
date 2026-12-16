import GapUnblockJA31.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA31.Proofs
open GapUnblockJA31 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro k _ A _ _ M _ f a x h0 ha _
  have h : ∃ φ : Multiplicative M →* A, ∀ a : M, φ (Multiplicative.ofAdd a) = f a :=
    ⟨{ toFun := fun m => f m.toAdd, map_one' := h0, map_mul' := fun m n => ha m.toAdd n.toAdd }, fun _ => rfl⟩
  exact h, by
  unfold claim0; rintro k _ A _ _ M _ f a x h0 ha rfl
  have h : ∃ φ : Multiplicative M →* A, ∀ a : M, φ (Multiplicative.ofAdd a) = f a :=
    ⟨{ toFun := fun m => f m.toAdd, map_one' := h0, map_mul' := fun m n => ha m.toAdd n.toAdd }, fun _ => rfl⟩
  rw [dite_eq_left h, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.lift_single, one_smul]; exact h.choose_spec a⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro k _ V _ _ G _ r g v x h _; exact h, by
  unfold claim1; rintro k _ V _ _ G _ r g v x h rfl
  have h : ∃ φ : Representation k G V, ∀ g v, φ g v = r g v := h
  rw [dite_eq_left h, Representation.asAlgebraHom_of]; exact h.choose_spec g v⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro k _ M _ I _ D a x d ⟨h, rfl⟩; exact Finset.inf_le (f := D) (Finsupp.mem_support_iff.mpr h)⟩

end GapUnblockJA31.Proofs
