import GapUnblockJA77.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA77.Proofs
open GapUnblockJA77 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ L _ _ M _ _ _ f hf c hc h
  have hm : LieModule R L M := h
  refine ⟨hm, LieModule.Cohomology.d₁₂ R L M (hf.mk' f), by funext x y; exact (hc x y).symm, ?_⟩
  rw [LieModule.Cohomology.mem_twoCocycle_iff]; exact LinearMap.congr_fun (LieModule.Cohomology.d₂₃_comp_d₁₂ R L M) _⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ L _ _ M _ _ _ f hf c hc x y; rw [hc, hc, ← lie_skew x y, hf.map_neg]; abel⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ L _ _ M _ _ _ f hf c hc x y z; rw [hc, hc, hc, hf.map_add, add_lie, add_lie, lie_add, hf.map_add]; abel⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ L _ _ M _ _ _ _ f hf c hc x y; rw [hc, trivial_lie_zero, trivial_lie_zero, sub_zero, zero_sub]⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ L _ _ M _ _ _ _ f hf c hc h x y; have := h x y; rw [hc, trivial_lie_zero, trivial_lie_zero, sub_zero, zero_sub] at this; exact neg_eq_zero.1 this⟩

end GapUnblockJA77.Proofs
