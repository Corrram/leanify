import GapUnblockJB531.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB531.Proofs
open GapUnblockJB531 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ p i j
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ p
  exact (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map p.2 p.1.2)).isUnit⟩

end GapUnblockJB531.Proofs
