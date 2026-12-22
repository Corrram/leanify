import GapIdealSheafSupportPoints.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapIdealSheafSupportPoints.Proofs
open GapIdealSheafSupportPoints Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C S
  exact fun i U => Set.mem_iInter.mp (S.t.supportSet_eq_iInter_zeroLocus ▸ S.h i) U⟩

end GapIdealSheafSupportPoints.Proofs
