import GapFilteredTriangleChoices.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFilteredTriangleChoices.Proofs
open GapFilteredTriangleChoices Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.h
  exact (CategoryTheory.IsFiltered.toSup_commutes S.O S.H S.a S.b S.m).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let := S.h
  exact (CategoryTheory.IsCofiltered.infTo_commutes S.O S.H S.a S.b S.m).symm⟩

end GapFilteredTriangleChoices.Proofs
