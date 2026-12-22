import GapUnblockJB510.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB510.Proofs
open GapUnblockJB510 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X p _
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X p _
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X p _ j
  rfl⟩

end GapUnblockJB510.Proofs
