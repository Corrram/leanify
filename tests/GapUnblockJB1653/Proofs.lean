import GapUnblockJB1653.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1653.Proofs
open GapUnblockJB1653 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.v
  let _ := z.e
  exact (SSet.Truncated.HomotopyCategory.isoTerminal z.X).inv_hom_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.v
  let _ := z.e
  exact (SSet.Truncated.HomotopyCategory.isTerminal z.X).hom_ext _ _⟩

end GapUnblockJB1653.Proofs
