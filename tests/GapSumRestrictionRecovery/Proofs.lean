import GapSumRestrictionRecovery.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSumRestrictionRecovery.Proofs
open GapSumRestrictionRecovery Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  exact (CategoryTheory.Functor.isoSum S.F).hom_inv_id_app S.X⟩

end GapSumRestrictionRecovery.Proofs
