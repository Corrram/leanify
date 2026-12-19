import GapUnblockJB1727.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1727.Proofs
open GapUnblockJB1727 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact SSet.QCat.forgetEnrichment.equiv.{0}.inverse.map_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact SSet.QCat.forgetEnrichment.equiv.{0}.functor.map_id _⟩

end GapUnblockJB1727.Proofs
