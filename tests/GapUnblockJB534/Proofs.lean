import GapUnblockJB534.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB534.Proofs
open GapUnblockJB534 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact p.B.dualSubmoduleParing_spec p.x p.y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  rfl⟩

end GapUnblockJB534.Proofs
