import GapUnblockJA22.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA22.Proofs
open GapUnblockJA22 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro G _ g h R _ _ x y ⟨rfl, rfl⟩; exact (map_mul _ _ _).symm⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro G _ R _ _ g r x y ⟨rfl, rfl⟩; simp [SkewMonoidAlgebra.single_mul_single]⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro G _ g R _ _ x h; exact SkewMonoidAlgebra.mem_support_iff.1 h⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro G _ H _ R _ _ φ g r x rfl; exact SkewMonoidAlgebra.mapDomain_single⟩

end GapUnblockJA22.Proofs
