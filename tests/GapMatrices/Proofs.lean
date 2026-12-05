import GapMatrices.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMatrices.Proofs
open GapMatrices Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ I _ _ A B; exact Matrix.det_mul A B⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ I _ _ A B; exact Matrix.trace_add A B⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ I _ _ A B; exact Matrix.det_transpose A⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ I _ _ A B h; exact h.isSymm⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ I _ _ A B; exact Matrix.transpose_transpose A⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ I _ _ A B; exact Matrix.trace_mul_comm A B⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ I _ _ A B i; rfl⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ I _ _ A B; exact Matrix.hadamard_comm A B⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro R _ I _ _ A B h
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  rwa [Matrix.det_transpose]⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro R _ _ I _ _ A h
  rw [Matrix.isUnit_iff_isUnit_det] at h
  exact Matrix.nondegenerate_of_det_ne_zero h.ne_zero⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro R _ n _ I _ _ _ A; exact Matrix.det_transpose A⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro R _ n _ I _ _ _ A B; exact Matrix.trace_mul_comm A B⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro R _ _ I _ _ A h; exact h.eq⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro R _ _ I _ _ A; exact Matrix.conjTranspose_conjTranspose A⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro R _ I _ _ A a i; exact Matrix.trace_single_eq_same i a⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro R _ I _ _ A; exact Matrix.charpoly_monic A⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro R _ I _ _ A; exact (Matrix.adjugate_transpose A).symm⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro R _ _ n _ I _ _ h A
  have := Matrix.charpoly_natDegree_eq_dim A
  rw [← h, cardOf, Set.ncard_univ, Nat.card_eq_fintype_card]; exact_mod_cast this⟩

end GapMatrices.Proofs
