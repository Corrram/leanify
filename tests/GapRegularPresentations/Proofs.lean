import GapRegularPresentations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRegularPresentations.Proofs
open GapRegularPresentations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact fun K => A.2.2.2.isLimit.fac K Limits.WalkingParallelPair.zero⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact fun K => A.2.2.2.isColimit.fac K Limits.WalkingParallelPair.one⟩

end GapRegularPresentations.Proofs
