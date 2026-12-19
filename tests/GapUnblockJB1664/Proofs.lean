import GapUnblockJB1664.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1664.Proofs
open GapUnblockJB1664 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.disc
  exact congrArg z.f (CategoryTheory.ConcreteCategory.congr_hom (AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace AddCommGrpCat z.R z.X).hom_inv_id z.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.disc
  exact (AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace AddCommGrpCat z.R z.X).inv_hom_id⟩

end GapUnblockJB1664.Proofs
