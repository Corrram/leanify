import GapSortJF24.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF24.Proofs
open GapSortJF24 Leanify.Types CategoryTheory

/- regulargen -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _; exact CategoryTheory.Coverage.toGrothendieck_toPrecoverage _⟩
/- regularcoverage -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _; exact ⟨CategoryTheory.regularCoverage C, rfl⟩⟩
/- coherentgen -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _; exact CategoryTheory.Coverage.toGrothendieck_toPrecoverage _⟩
/- coherentcoverage -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ _; exact ⟨CategoryTheory.coherentCoverage C, rfl⟩⟩
/- extensivegen -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ _; exact CategoryTheory.Coverage.toGrothendieck_toPrecoverage _⟩
/- extensivecoverage -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ _; exact ⟨CategoryTheory.extensiveCoverage C, rfl⟩⟩

end GapSortJF24.Proofs
