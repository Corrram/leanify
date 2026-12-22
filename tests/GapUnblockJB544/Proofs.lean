import GapUnblockJB544.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB544.Proofs
open GapUnblockJB544 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact sSetTopAdj_unit_app_app_down _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact SSet.toTopSimplex.hom_inv_id_app p.t⟩

end GapUnblockJB544.Proofs
