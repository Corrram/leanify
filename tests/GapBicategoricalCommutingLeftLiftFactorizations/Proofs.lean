import GapBicategoricalCommutingLeftLiftFactorizations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBicategoricalCommutingLeftLiftFactorizations.Proofs
open GapBicategoricalCommutingLeftLiftFactorizations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.i
  let := S.j
  exact Bicategory.LeftLift.IsKan.fac (Bicategory.LanLift.CommuteWith.isKanWhisker S.f S.g S.t S.H S.h) S.s⟩

end GapBicategoricalCommutingLeftLiftFactorizations.Proofs
