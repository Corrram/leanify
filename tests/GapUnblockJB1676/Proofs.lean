import GapUnblockJB1676.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1676.Proofs
open GapUnblockJB1676 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rw [CategoryTheory.Iso.inv_hom_id]
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ((SSet.chainComplexFunctorObjCompMapIso (CategoryTheory.Functor.id AddCommGrpCat.{0}) z.R).app z.X).hom_inv_id⟩

end GapUnblockJB1676.Proofs
