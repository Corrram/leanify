import GapUnblockJA23.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA23.Proofs
open GapUnblockJA23 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro R _ A _ _ _ x y a b ⟨rfl, rfl⟩; exact (Unitization.inr_mul R a b).symm⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro R _ A _ _ _ x y r a ⟨rfl, rfl⟩; exact Unitization.inl_mul_inr r a⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro R _ A _ _ _ x y r a ⟨rfl, rfl, rfl⟩; exact Unitization.ext (sub_self x.fst) (sub_zero x.snd)⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro R _ A _ _ _ B _ _ f c x hs ha _
  have h : ∃ φ : A →ₙₐ[R] B, ⇑φ = f :=
    ⟨{ toFun := f, map_smul' := hs, map_zero' := by simpa using hs 0 0, map_add' := fun a b => (ha a b).1, map_mul' := fun a b => (ha a b).2 }, rfl⟩
  exact h, by
  unfold claim3; rintro R _ A _ _ _ B _ _ f c x hs ha rfl
  have h : ∃ φ : A →ₙₐ[R] B, ⇑φ = f :=
    ⟨{ toFun := f, map_smul' := hs, map_zero' := by simpa using hs 0 0, map_add' := fun a b => (ha a b).1, map_mul' := fun a b => (ha a b).2 }, rfl⟩
  rw [dite_eq_left h]; have := congrFun h.choose_spec c; simpa using this⟩

end GapUnblockJA23.Proofs
