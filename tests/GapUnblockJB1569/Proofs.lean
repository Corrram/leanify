import GapUnblockJB1569.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1569.Proofs
open GapUnblockJB1569 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact totallyBounded_interUnionBalls z.h z.x z.u⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.comp
  exact isCompact_closure_interUnionBalls z.h z.x z.u⟩

end GapUnblockJB1569.Proofs
