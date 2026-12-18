import GapUnblockJB290.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB290.Proofs
open GapUnblockJB290 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ p
  let := p.1.metric
  exact p.1.isom.dist_eq p.2.1 p.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ x
  rfl⟩

end GapUnblockJB290.Proofs
