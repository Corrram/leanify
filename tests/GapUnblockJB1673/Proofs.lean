import GapUnblockJB1673.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1673.Proofs
open GapUnblockJB1673 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (FundamentalGroupoid.punitEquivDiscretePUnit.{0,0}.unitIso.app z.x).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact FundamentalGroupoid.punitEquivDiscretePUnit.{0,0}.functor.map_id _⟩

end GapUnblockJB1673.Proofs
