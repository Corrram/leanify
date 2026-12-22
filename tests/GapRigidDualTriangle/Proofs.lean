import GapRigidDualTriangle.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRigidDualTriangle.Proofs
open GapRigidDualTriangle Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.m
  exact ⟨(S.t.leftDual S.X).exact.coevaluation_evaluation', (S.t.rightDual S.X).exact.evaluation_coevaluation'⟩⟩

end GapRigidDualTriangle.Proofs
