import GapSortJF74.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF74.Proofs
open GapSortJF74 Leanify.Types CategoryTheory AlgebraicGeometry

/- modsemimod -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _; exact inferInstanceAs (CategoryTheory.Functor.IsEquivalence (ModuleCat.equivalenceSemimoduleCat.{0} (R := R)).functor)⟩

end GapSortJF74.Proofs
