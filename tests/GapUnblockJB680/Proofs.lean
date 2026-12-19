import GapUnblockJB680.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB680.Proofs
open GapUnblockJB680 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  let _ := z.prob
  exact MeasureTheory.isProjectiveMeasureFamily_pi (X := fun _ : ℕ => X) z.μ⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  let _ := z.prob
  rw [MeasureTheory.cylinder, ← MeasureTheory.Measure.map_apply (Finset.measurable_restrict _) z.h, MeasureTheory.Measure.infinitePiNat_map_restrict]⟩

end GapUnblockJB680.Proofs
