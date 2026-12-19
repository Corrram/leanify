import GapGradedSummandValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGradedSummandValues.Proofs
open GapGradedSummandValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.z
  let := S.d
  let := S.h
  exact S.X.ιMapObjOrZero_eq S.p S.i (S.p S.i) rfl⟩

end GapGradedSummandValues.Proofs
