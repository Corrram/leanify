import GapUnblockJB1635.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1635.Proofs
open GapUnblockJB1635 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact SSet.hoFunctor.unitHomEquiv_eq _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (SSet.hoFunctor.terminalIso.{0}).hom_inv_id⟩

end GapUnblockJB1635.Proofs
