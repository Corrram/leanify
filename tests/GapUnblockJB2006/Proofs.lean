import GapUnblockJB2006.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2006.Proofs
open GapUnblockJB2006 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact Set.mem_iUnion.mp (show z.x ∈ ⋃ i, z.k.toFun i by rw [z.k.iUnion_eq']; exact Set.mem_univ _)⟩

end GapUnblockJB2006.Proofs
