import GapJoinPairComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapJoinPairComparisons.Proofs
open GapJoinPairComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro S
  exact (Join.mapPairComp S.F S.G S.H S.K).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro S
  exact (Join.mapPairComp S.F S.G S.H S.K).inv_hom_id⟩

end GapJoinPairComparisons.Proofs
