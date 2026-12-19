import GapOneHypercoverMultiforkValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOneHypercoverMultiforkValues.Proofs
open GapOneHypercoverMultiforkValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  exact GrothendieckTopology.OneHypercover.multiforkLift_map (E := S.E) (F := S.P) S.c S.i⟩

end GapOneHypercoverMultiforkValues.Proofs
