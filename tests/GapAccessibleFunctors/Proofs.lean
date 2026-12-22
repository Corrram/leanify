import GapAccessibleFunctors.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAccessibleFunctors.Proofs
open GapAccessibleFunctors Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro k C c D d F h
  obtain ⟨r, h⟩ := h
  let _ := Fact.mk r
  exact CategoryTheory.Functor.isAccessible_of_isCardinalAccessible F k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c D d E e F G h
  have hF : CategoryTheory.Functor.IsAccessible.{0} F := h.1
  have hG : CategoryTheory.Functor.IsAccessible.{0} G := h.2
  exact (inferInstance : CategoryTheory.Functor.IsAccessible.{0} (F ⋙ G))⟩

end GapAccessibleFunctors.Proofs
