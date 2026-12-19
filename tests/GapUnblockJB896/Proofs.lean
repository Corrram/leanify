import GapUnblockJB896.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB896.Proofs
open GapUnblockJB896 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ z
  exact z.t.inv_mul⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ z
  exact z.t.mul_inv⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ z
  exact Matrix.TransvectionStruct.toMatrix_sumInl _ _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro K _ z
  exact Matrix.TransvectionStruct.toMatrix_reindexEquiv _ _⟩

end GapUnblockJB896.Proofs
