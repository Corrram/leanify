import GapUnblockJB356.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB356.Proofs
open GapUnblockJB356 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  exact congrArg (Sigma.mk p.1) (Subspace.dualAnnihilator_dualCoannihilator_eq (W := p.2))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  exact Subspace.dualRestrict_surjective (W := p.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  exact (Subspace.dualRestrict_leftInverse p.2).injective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ p
  exact Subspace.dualPairing_nondegenerate p.2⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro K _ p
  exact Subspace.dualCopairing_nondegenerate p.2⟩

end GapUnblockJB356.Proofs
