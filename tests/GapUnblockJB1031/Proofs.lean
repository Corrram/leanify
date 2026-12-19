import GapUnblockJB1031.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1031.Proofs
open GapUnblockJB1031 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (UnitAddTorus.mFourierBasis_repr _ z.a).trans (UnitAddTorus.mFourierCoeff_toLp z.f z.a)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact congrFun UnitAddTorus.coe_mFourierBasis z.a⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact UnitAddTorus.orthonormal_mFourier⟩

end GapUnblockJB1031.Proofs
