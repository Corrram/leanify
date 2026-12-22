import GapUnblockJB261.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB261.Proofs
open GapUnblockJB261 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ A
  exact A.isClosed'⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ A
  exact A.isClopen'⟩

end GapUnblockJB261.Proofs
