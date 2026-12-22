import GapUnblockJB488.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB488.Proofs
open GapUnblockJB488 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact ProfiniteAddGrp.ProfiniteCompletion.denseRange p.1⟩

end GapUnblockJB488.Proofs
