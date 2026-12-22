import GapUnblockJA41.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA41.Proofs
open GapUnblockJA41 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro A _ a b h x y hh _
  have h2 : IsUnit (2 : A) := ⟨⟨2, h, hh, by rw [← hh]; exact (Commute.ofNat_right h 2).eq⟩, rfl⟩
  exact h2, by
  unfold claim0; rintro A _ _ _ h x y hh ⟨rfl, rfl⟩
  have h2 : IsUnit (2 : A) := ⟨⟨2, h, hh, by rw [← hh]; exact (Commute.ofNat_right h 2).eq⟩, rfl⟩
  rw [dite_eq_left h2]; let := h2.invertible
  exact (SymAlg.sym_mul_sym (α := A) x y).trans (by rw [invOf_eq_right_inv hh])⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro A _ a b h x y hh _
  have h2 : IsUnit (2 : A) := ⟨⟨2, h, hh, by rw [← hh]; exact (Commute.ofNat_right h 2).eq⟩, rfl⟩
  exact h2, by
  unfold claim1; rintro A _ x y h _ _ hh ⟨rfl, rfl⟩
  have h2 : IsUnit (2 : A) := ⟨⟨2, h, hh, by rw [← hh]; exact (Commute.ofNat_right h 2).eq⟩, rfl⟩
  rw [dite_eq_left h2]; let := h2.invertible
  exact ((SymAlg.unsym_mul (α := A) x y).trans (by rw [invOf_eq_right_inv hh]; rfl)).symm⟩

end GapUnblockJA41.Proofs
