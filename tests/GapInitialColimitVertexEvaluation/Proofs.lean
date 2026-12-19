import GapInitialColimitVertexEvaluation.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInitialColimitVertexEvaluation.Proofs
open GapInitialColimitVertexEvaluation Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.j
  let := S.r
  exact (Limits.colimitOfDiagramInitial S.h S.F).fac S.A S.i⟩

end GapInitialColimitVertexEvaluation.Proofs
