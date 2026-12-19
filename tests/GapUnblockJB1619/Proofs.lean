import GapUnblockJB1619.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1619.Proofs
open GapUnblockJB1619 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact SSet.boundary.faceSingletonComplIso_inv_ι z.i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact SSet.modelCategoryQuillen.boundary_ι_mem_I _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact SSet.modelCategoryQuillen.horn_ι_mem_J _ _⟩

end GapUnblockJB1619.Proofs
