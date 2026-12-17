import GapUnblockJA38.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA38.Proofs
open GapUnblockJA38 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; rintro R _ _ _ I J a f ha hI hf hJ
  have hI0 : I ≠ ⊥ := by rintro rfl; exact hI (by ext; exact Submodule.mem_bot _)
  have hJ0 : J ≠ ⊥ := by
    rintro rfl; obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
    have := (hJ (f x)).1 ⟨x, hx, rfl⟩
    rw [hf] at this; exact mul_ne_zero ha hx0 (by simpa using this)
  exact ⟨⟨I, rfl, hI0⟩, ⟨J, rfl, hJ0⟩⟩, by
  unfold claim0; rintro R _ _ _ I J a f ha hI hf hJ
  have hI0 : I ≠ ⊥ := by rintro rfl; exact hI (by ext; exact Submodule.mem_bot _)
  have hJ0 : J ≠ ⊥ := by
    rintro rfl; obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
    have := (hJ (f x)).1 ⟨x, hx, rfl⟩
    rw [hf] at this; exact mul_ne_zero ha hx0 (by simpa using this)
  have h1 : ∃ L : Ideal R, (L : Set R) = I ∧ L ≠ ⊥ := ⟨I, rfl, hI0⟩
  have h2 : ∃ L : Ideal R, (L : Set R) = J ∧ L ≠ ⊥ := ⟨J, rfl, hJ0⟩
  have e1 : h1.choose = I := SetLike.coe_injective h1.choose_spec.1
  have e2 : h2.choose = J := SetLike.coe_injective h2.choose_spec.1
  rw [dite_eq_left h1, dite_eq_left h2]
  refine ClassGroup.mk0_eq_mk0_iff.2 ⟨a, 1, ha, one_ne_zero, ?_⟩
  change Ideal.span {a} * h1.choose = Ideal.span {1} * h2.choose
  rw [e1, e2, Ideal.span_singleton_one, Ideal.top_mul]; ext x
  rw [Ideal.mem_span_singleton_mul, ← hJ]; simp [hf]⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ _ _ c d _
  obtain ⟨⟨I, hI⟩, rfl⟩ := ClassGroup.mk0_surjective c
  rw [(ClassGroup.mk0_eq_one_iff hI).2 (IsPrincipalIdealRing.principal I), one_mul]⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; rename_i z h
  refine ⟨z, rfl, ?_⟩; rintro rfl; exact h (by ext; exact Submodule.mem_bot _), by
  unfold claim2; intro R _ _ _ c
  obtain ⟨⟨I, hI⟩, rfl⟩ := ClassGroup.mk0_surjective c
  have hI0 : I ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.1 hI
  have h1 : ∃ L : Ideal R, (L : Set R) = I ∧ L ≠ ⊥ := ⟨I, rfl, hI0⟩
  have e1 : h1.choose = I := SetLike.coe_injective h1.choose_spec.1
  refine ⟨I, fun h => hI0 (SetLike.coe_injective (h.trans (by ext; exact (Submodule.mem_bot R).symm))), ?_⟩
  rw [dite_eq_left h1]; congr 1; exact Subtype.ext e1.symm⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; rintro R _ _ _ K _ _ _ _ _ ⟨J, rfl⟩ h0; exact ⟨Units.mk0 J (fun h => h0 (by rw [h]; ext; simp; exact Iff.rfl)), rfl⟩, by
  unfold claim3; intro R _ _ _ K _ _ _ c
  refine ClassGroup.induction (K := K) (fun J => ?_) c
  refine ⟨_, ⟨(J : FractionalIdeal (nonZeroDivisors R) K), rfl⟩, fun h0 => J.ne_zero (SetLike.coe_injective (h0.trans (by ext; simp; exact Iff.rfl))), ?_⟩
  split_ifs with h
  · congr 1; exact Units.ext (SetLike.coe_injective h.choose_spec.symm)
  · exact absurd ⟨J, rfl⟩ h⟩

end GapUnblockJA38.Proofs
