import GapUnblockJB727.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB727.Proofs
open GapUnblockJB727 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  exact MeasureTheory.IsStronglyPredictable.iff_measurable_add_one⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact MeasureTheory.Filtration.stronglyMeasurable_limitProcess⟩

end GapUnblockJB727.Proofs
