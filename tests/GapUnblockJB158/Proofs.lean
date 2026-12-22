import GapUnblockJB158.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB158.Proofs
open GapUnblockJB158 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ U
  exact U.isClopen'.isClosed⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro L _ p
  rw [map_top]
  trivial⟩

end GapUnblockJB158.Proofs
