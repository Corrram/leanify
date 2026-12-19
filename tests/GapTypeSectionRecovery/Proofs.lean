import GapTypeSectionRecovery.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTypeSectionRecovery.Proofs
open GapTypeSectionRecovery Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C S
  exact (CategoryTheory.evalEquiv S.P S.h C).symm_apply_apply S.x⟩

end GapTypeSectionRecovery.Proofs
