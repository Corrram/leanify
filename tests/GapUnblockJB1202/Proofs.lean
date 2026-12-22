import GapUnblockJB1202.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1202.Proofs
open GapUnblockJB1202 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  let _ := z.h
  exact MeasureTheory.Measure.tprod_tprod z.l z.μ z.s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  let _ := z.h
  exact MeasureTheory.Measure.sigmaFinite_tprod z.l z.μ⟩

end GapUnblockJB1202.Proofs
