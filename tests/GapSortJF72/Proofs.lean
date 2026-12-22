import GapSortJF72.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF72.Proofs
open GapSortJF72 Leanify.Types CategoryTheory AlgebraicGeometry

/- tensoralg -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _; exact (AlgCat.tensorAlgebraAdj R).leftAdjoint_preservesColimits⟩

end GapSortJF72.Proofs
