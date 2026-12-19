import GapUnblockJB1615.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1615.Proofs
open GapUnblockJB1615 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.ns
  exact (SSet.Nonsingular.iso z.s.simplex z.s.nonDegenerate).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.ns
  exact (SSet.Nonsingular.iso z.s.simplex z.s.nonDegenerate).inv_hom_id⟩

end GapUnblockJB1615.Proofs
