import GapUnblockJB764.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB764.Proofs
open GapUnblockJB764 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact p.h.norm_le p.t p.t.property p.x (Metric.mem_closedBall_self p.R.property)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  exact p.h.continuousOn p.x (Metric.mem_closedBall_self p.R.property)⟩

end GapUnblockJB764.Proofs
