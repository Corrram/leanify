import GapUnblockJB115.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB115.Proofs
open GapUnblockJB115 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ p
  exact p.2.closed_C⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ p
  exact p.2.open_U⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ x U _
  exact U.2.isOpen⟩

end GapUnblockJB115.Proofs
