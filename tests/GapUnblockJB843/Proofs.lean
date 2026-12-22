import GapUnblockJB843.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB843.Proofs
open GapUnblockJB843 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (CategoryTheory.SimplicialObject.skAdj (C := Type 0) z.n).left_triangle_components _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (CategoryTheory.SimplicialObject.coskAdj (C := Type 0) z.n).right_triangle_components _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact (CategoryTheory.SimplicialObject.Truncated.sk.fullyFaithful (C := Type 0) z.n).preimage_map _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact (CategoryTheory.SimplicialObject.Truncated.cosk.fullyFaithful (C := Type 0) z.n).preimage_map _⟩

end GapUnblockJB843.Proofs
