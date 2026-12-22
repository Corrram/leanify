import GapUnblockJB1655.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1655.Proofs
open GapUnblockJB1655 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (SSet.Truncated.HomotopyCategory.BinaryProduct.associativityIso z.X z.Y z.Z).inv_hom_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (SSet.Truncated.HomotopyCategory.BinaryProduct.associativity'Iso z.X z.Y z.Z).hom_inv_id⟩

end GapUnblockJB1655.Proofs
