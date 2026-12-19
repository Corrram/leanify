import GapSectionCorrespondenceValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSectionCorrespondenceValues.Proofs
open GapSectionCorrespondenceValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  let := S.u
  let := S.v
  exact ((Over.coreHomEquivToOverSections S.I).homEquiv S.A S.X).symm_apply_apply⟩

end GapSectionCorrespondenceValues.Proofs
