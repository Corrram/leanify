import GapUnblockJB1669.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1669.Proofs
open GapUnblockJB1669 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (AlgebraicTopology.singularChainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} z.n).left_triangle_components _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (AlgebraicTopology.singularChainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} z.n).right_triangle_components _⟩

end GapUnblockJB1669.Proofs
