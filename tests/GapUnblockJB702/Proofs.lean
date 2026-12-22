import GapUnblockJB702.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB702.Proofs
open GapUnblockJB702 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z
  exact TensorProduct.one_gradedMul (fun _ : ℕ => R) (fun _ : ℕ => R) z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ z
  exact TensorProduct.gradedComm_gradedMul (fun _ : ℕ => R) (fun _ : ℕ => R) z.x z.y⟩

end GapUnblockJB702.Proofs
