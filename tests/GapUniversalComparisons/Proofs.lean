import GapUniversalComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUniversalComparisons.Proofs
open GapUniversalComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact A.2.2.2.2.w⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact A.2.2.2.2.w⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro J j C c F A _
  exact A.2.isWeakLimit.fac⟩

end GapUniversalComparisons.Proofs
