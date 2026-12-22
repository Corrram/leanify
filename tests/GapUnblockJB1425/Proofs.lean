import GapUnblockJB1425.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1425.Proofs
open GapUnblockJB1425 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact map_add (Function.locallyFinsuppWithin.toClosedBall z.r) _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact map_sub (Function.locallyFinsuppWithin.toClosedBall z.r) _ _⟩

end GapUnblockJB1425.Proofs
