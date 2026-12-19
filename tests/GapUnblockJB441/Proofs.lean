import GapUnblockJB441.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB441.Proofs
open GapUnblockJB441 Leanify.Types

attribute [local instance] JBRieszCompactOf.sep JBRieszCompactOf.lc JBRieszCompactOf.meas JBRieszCompactOf.borel
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact contentRegular_rieszContent p.L⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact MeasureTheory.Content.measure_eq_content_of_regular _ (contentRegular_rieszContent p.L) p.K⟩

end GapUnblockJB441.Proofs
