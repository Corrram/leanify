import GapUnblockJB1794.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1794.Proofs
open GapUnblockJB1794 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.v ((TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivUnitIso z.F z.U).app z.c).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ((TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivUnitIso z.F z.U).app z.c).hom_inv_id⟩

end GapUnblockJB1794.Proofs
