import GapUnblockJB291.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB291.Proofs
open GapUnblockJB291 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ T
  exact T.toIsTopologicalGroup⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ T
  exact T.toIsTopologicalAddGroup⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ T
  exact T.toIsTopologicalRing⟩

end GapUnblockJB291.Proofs
