import GapUnblockJB2007.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2007.Proofs
open GapUnblockJB2007 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact z.c.mono' ⟨z.k.toFun z.n,z.k.isCompact' _⟩ ⟨z.k.toFun (z.n+1),z.k.isCompact' _⟩ (Set.Subset.trans (z.k.subset_interior_succ' _) interior_subset)⟩

end GapUnblockJB2007.Proofs
