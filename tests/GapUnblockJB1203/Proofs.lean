import GapUnblockJB1203.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1203.Proofs
open GapUnblockJB1203 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  exact MeasureTheory.Measure.tprod_cons z.a z.l z.μ⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact MeasureTheory.Measure.tprod_nil z.μ⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  let _ := z.h
  exact MeasureTheory.Measure.tprod_tprod (z.a :: z.l) z.μ z.s⟩

end GapUnblockJB1203.Proofs
