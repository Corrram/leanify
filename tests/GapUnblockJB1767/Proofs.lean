import GapUnblockJB1767.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1767.Proofs
open GapUnblockJB1767 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse z.X z.Y).map_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ((SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse z.X z.Y).obj z.x).map_id _⟩

end GapUnblockJB1767.Proofs
