import GapUnblockJB319.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB319.Proofs
open GapUnblockJB319 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro I T
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro I T
  exact T.1.nonempty_coe⟩

end GapUnblockJB319.Proofs
