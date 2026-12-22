import GapPointwiseRangeFactorization.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPointwiseRangeFactorization.Proofs
open GapPointwiseRangeFactorization Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  exact inferInstanceAs (CategoryTheory.Epi (CategoryTheory.Subfunctor.toRange A.2.2))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A h
  exact inferInstanceAs (CategoryTheory.IsIso (CategoryTheory.Subfunctor.toRange A.2.2))⟩

end GapPointwiseRangeFactorization.Proofs
