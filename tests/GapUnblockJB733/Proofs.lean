import GapUnblockJB733.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB733.Proofs
open GapUnblockJB733 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact HasOuterApproxClosed.apprSeq_apply_eq_one z.h z.n z.hx⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.h
  exact IsUnifLocDoublingMeasure.eventually_measure_le_doublingConstant_mul z.μ⟩

end GapUnblockJB733.Proofs
