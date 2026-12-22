import GapUnblockJB1211.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1211.Proofs
open GapUnblockJB1211 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact MeasureTheory.Measure.lintegral_join (m := z.ν) measurable_id.aemeasurable⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact MeasureTheory.lintegral_dirac' z.μ (MeasureTheory.Measure.measurable_lintegral measurable_id)⟩

end GapUnblockJB1211.Proofs
