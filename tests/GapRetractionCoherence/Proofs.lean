import GapRetractionCoherence.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRetractionCoherence.Proofs
open GapRetractionCoherence Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro B b A
  exact A.2.2.comm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro B b A
  exact A.2.2.left_triangle⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro B b f A _
  exact A.2.adj.left_triangle⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro B b f A _
  exact A.2.adj.left_triangle⟩

end GapRetractionCoherence.Proofs
