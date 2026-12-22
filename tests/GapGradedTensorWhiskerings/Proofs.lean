import GapGradedTensorWhiskerings.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGradedTensorWhiskerings.Proofs
open GapGradedTensorWhiskerings Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.m
  let := S.i
  let := S.h
  let := S.j
  let := S.k
  exact CategoryTheory.GradedObject.Monoidal.tensorHom_def S.f S.g⟩

end GapGradedTensorWhiskerings.Proofs
