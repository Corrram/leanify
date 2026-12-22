import GapSortJF73.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF73.Proofs
open GapSortJF73 Leanify.Types CategoryTheory AlgebraicGeometry

/- forgetmodab -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _; exact inferInstanceAs (CategoryTheory.Functor.Faithful (CategoryTheory.forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}))⟩
/- forgetalgring -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _; exact inferInstanceAs (CategoryTheory.Functor.Faithful (CategoryTheory.forget₂ (AlgCat.{0} R) RingCat.{0}))⟩

end GapSortJF73.Proofs
