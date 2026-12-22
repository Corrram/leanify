import GapUnblockJB1608.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1608.Proofs
open GapUnblockJB1608 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.fin
  let _ := z.bd
  exact z.X.dim_le_of_nonDegenerate (n := z.s.dim) ⟨z.s.simplex, z.s.nonDegenerate⟩ z.d⟩

end GapUnblockJB1608.Proofs
