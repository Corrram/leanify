import GapUnblockJB1201.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1201.Proofs
open GapUnblockJB1201 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z i h
  exact MeasureTheory.Measure.ofMeasurable_apply i (z.hp i h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact (z.p.toMeasurableSet z.hs z.hp).sup_parts⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  exact (z.p.toMeasurableSet z.hs z.hp).disjoint⟩

end GapUnblockJB1201.Proofs
