import GapUnblockJB1726.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1726.Proofs
open GapUnblockJB1726 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.v (SSet.QCat.forgetEnrichment.equiv.{0}.counitIso.app z.X).inv_hom_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (SSet.QCat.forgetEnrichment.equiv.{0}.counitIso.app z.X).hom_inv_id⟩

end GapUnblockJB1726.Proofs
