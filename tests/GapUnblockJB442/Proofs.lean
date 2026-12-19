import GapUnblockJB442.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB442.Proofs
open GapUnblockJB442 Leanify.Types

attribute [local instance] JBRieszCompactOf.sep JBRieszCompactOf.lc JBRieszCompactOf.meas JBRieszCompactOf.borel
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact MeasureTheory.VectorMeasure.ennrealToMeasure_apply (v := MeasureTheory.ennrealPreVariation p.f p.sub p.empty) p.meas⟩

end GapUnblockJB442.Proofs
