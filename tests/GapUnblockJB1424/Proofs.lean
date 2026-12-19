import GapUnblockJB1424.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1424.Proofs
open GapUnblockJB1424 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact congrArg (fun m : ℤ => (m : ℝ)) (Function.locallyFinsuppWithin.toClosedBall_eval_within z.f z.hx)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact Function.locallyFinsuppWithin.toClosedBall_support_subset_closedBall z.f⟩

end GapUnblockJB1424.Proofs
