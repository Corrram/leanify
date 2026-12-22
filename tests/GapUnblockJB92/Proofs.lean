import GapUnblockJB92.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB92.Proofs
open GapUnblockJB92 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ U V _
  exact V.2.obj.isOpen⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ V
  exact V.isCompact⟩

end GapUnblockJB92.Proofs
