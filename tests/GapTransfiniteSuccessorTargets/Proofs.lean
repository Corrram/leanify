import GapTransfiniteSuccessorTargets.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTransfiniteSuccessorTargets.Proofs
open GapTransfiniteSuccessorTargets Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  let := S.u
  exact SmallObject.iterationFunctorMapSuccAppArrowIso_hom_right_right_comp S.I S.κ S.f S.j⟩

end GapTransfiniteSuccessorTargets.Proofs
