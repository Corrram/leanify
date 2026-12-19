import GapYonedaColimitComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapYonedaColimitComparisons.Proofs
open GapYonedaColimitComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact (CategoryTheory.Coyoneda.colimitCoconeIsColimit (Opposite.op A.1)).fac A.2.1 A.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact (CategoryTheory.yonedaYonedaColimit A.2.1).hom_inv_id_app (Opposite.op A.2.2)⟩

end GapYonedaColimitComparisons.Proofs
