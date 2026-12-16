import GapUnblockJA29.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA29.Proofs
open GapUnblockJA29 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro M _ _ a C hC; exact ⟨a, (Set.ext hC).symm⟩, by
  unfold claim0; intro M _ _ a C hC
  have h : ∃ x : M, {b | Associates.mk b = Associates.mk x} = C := ⟨a, (Set.ext hC).symm⟩
  rw [dite_eq_left h, hC]
  have : h.choose ∈ {b | Associates.mk b = Associates.mk h.choose} := rfl
  rw [h.choose_spec] at this
  exact (Associates.mk_out _).trans ((hC _).1 this)⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G _ X _ S x hx g; exact (SubMulAction.closure G S).smul_mem g (SubMulAction.subset_closure hx)⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro G _ X _ S B hB p
  obtain rfl : B = SubAddAction.closure G S := Set.ext hB
  exact ⟨fun h => SubAddAction.subset_closure h, fun h => SubAddAction.closure_le.2 le_rfl h⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ _ A _ _ _ _ S a ha b hb
  exact mul_mem (star_mem (NonUnitalStarAlgebra.subset_adjoin R S ha)) (NonUnitalStarAlgebra.subset_adjoin R S hb)⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ _ A _ _ _ _ _ _ _ a; exact mul_mem (NonUnitalStarAlgebra.elemental.star_self_mem R a) (NonUnitalStarAlgebra.elemental.self_mem R a)⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ _ A _ _ _ _ _ _ _ a c h; exact star_mem h⟩

end GapUnblockJA29.Proofs
