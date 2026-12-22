import GapUnblockJA12.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA12.Proofs
open GapUnblockJA12 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ R _ s t; exact ⟨⟨⟨m, rfl⟩, fun _ => ⟨n, rfl⟩⟩, fun _ => ⟨m + n, by push_cast; rfl⟩⟩, by
  unfold claim0; rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ R _ f g ⟨rfl, rfl⟩
  rw [← Int.cast_add, Int.floor_intCast, Int.floor_intCast, Int.floor_intCast]; exact (LaurentPolynomial.T_add _ _).symm⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro R _ f g a b ⟨rfl, rfl⟩; exact (map_mul _ _ _).symm⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro x hx R _ z s; exact ⟨hx, fun _ => hx⟩, by
  unfold claim2; rintro n - R _ f g rfl; simp⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; rintro _ ⟨n, rfl⟩ R _ z s -; exact ⟨n, by simp⟩, by
  unfold claim3; rintro _ ⟨n, rfl⟩ R _ p f rfl
  rw [Nat.floor_natCast, ← Int.cast_natCast, Int.floor_intCast, Polynomial.toLaurent_apply]
  exact Finsupp.mapDomain_apply_of_injective Nat.cast_injective _ _⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; rintro R _ y z s ⟨h, -⟩; exact h, by
  unfold claim4; rintro R _ f a u ⟨h, rfl⟩; rw [dite_eq_left h, LaurentPolynomial.smeval_C]; simp⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro x hx R _ z
  refine ⟨fun {_} => hx, ?_⟩
  rintro _ rfl h
  have := LaurentPolynomial.degree_T (R := R) ⌊x⌋
  rw [h, LaurentPolynomial.degree_zero] at this; simp at this, by
  unfold claim5; rintro _ ⟨n, rfl⟩ R _ f _ rfl; rw [LaurentPolynomial.degree_T]; simp⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro R _ x y z a ⟨rfl, rfl, rfl⟩; exact Quaternion.re_add_im x⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro R _ x y a b ⟨rfl, rfl⟩; exact map_mul _ _ _⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro R _ x y a ⟨rfl, rfl⟩; exact Quaternion.self_mul_star x⟩

end GapUnblockJA12.Proofs
