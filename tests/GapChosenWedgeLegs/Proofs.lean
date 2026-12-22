import GapChosenWedgeLegs.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapChosenWedgeLegs.Proofs
open GapChosenWedgeLegs Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.h
  exact CategoryTheory.Limits.chosenEnd.condition A.F A.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.h
  exact CategoryTheory.Limits.chosenCoend.condition A.F A.f⟩

end GapChosenWedgeLegs.Proofs
