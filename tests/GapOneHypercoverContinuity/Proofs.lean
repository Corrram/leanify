import GapOneHypercoverContinuity.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOneHypercoverContinuity.Proofs
open GapOneHypercoverContinuity Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c D d F J K h
  let _ : CategoryTheory.Functor.PreservesOneHypercovers.{0} F J K := h
  exact inferInstanceAs (CategoryTheory.Functor.IsContinuous F J K)⟩

end GapOneHypercoverContinuity.Proofs
