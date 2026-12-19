import GapUnblockJB1631.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1631.Proofs
open GapUnblockJB1631 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.disc
  exact (TopCat.toSSetIsoConst (TopCat.of E)).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.disc
  exact (TopCat.toSSetIsoConst (TopCat.of E)).inv_hom_id⟩

end GapUnblockJB1631.Proofs
