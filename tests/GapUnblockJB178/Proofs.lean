import GapUnblockJB178.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB178.Proofs
open GapUnblockJB178 Leanify.Types
open MeasureTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro f x
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X m
  let := m.toMeasurableSpace
  exact measure_empty⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X p
  let := p
  exact fun _ h => h.measurableSet⟩

end GapUnblockJB178.Proofs
