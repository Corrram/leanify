import GapUnblockJB725.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB725.Proofs
open GapUnblockJB725 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  let _ := z.prob
  exact z.h.continuous_comp z.f.continuous⟩

end GapUnblockJB725.Proofs
