import GapUnblockJB1707.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1707.Proofs
open GapUnblockJB1707 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (SSet.prodStdSimplex.isoNerve.{0} z.m z.n).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (SSet.prodStdSimplex.isoNerve.{0} z.m z.n).inv_hom_id⟩

end GapUnblockJB1707.Proofs
