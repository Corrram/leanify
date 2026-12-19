import GapUnblockJB1030.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1030.Proofs
open GapUnblockJB1030 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact UnitAddTorus.mFourier_add⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact UnitAddTorus.mFourier_norm⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact UnitAddTorus.mFourierSubalgebra_separatesPoints⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact (UnitAddTorus.measurableEquivPiIoc z.l).symm_apply_apply _⟩

end GapUnblockJB1030.Proofs
