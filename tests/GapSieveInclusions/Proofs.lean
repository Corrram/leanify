import GapSieveInclusions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSieveInclusions.Proofs
open GapSieveInclusions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c X S _
  exact congrArg (Sigma.mk S.1) (CategoryTheory.Sieve.sieveOfSubfunctor_functorInclusion (S := S.2))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c X S _
  rfl⟩

end GapSieveInclusions.Proofs
