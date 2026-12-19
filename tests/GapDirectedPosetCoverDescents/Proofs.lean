import GapDirectedPosetCoverDescents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDirectedPosetCoverDescents.Proofs
open GapDirectedPosetCoverDescents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro S
  let := S.r
  let := S.d
  let := S.n
  let := S.i
  exact (CardinalDirectedPoset.isColimitCoconeOfPredicateSet (J := S.J) S.P S.h).desc_self⟩

end GapDirectedPosetCoverDescents.Proofs
