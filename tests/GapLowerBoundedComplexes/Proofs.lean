import GapLowerBoundedComplexes.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLowerBoundedComplexes.Proofs
open GapLowerBoundedComplexes Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h A
  exact A.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC h A
  exact A.property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC h A h H i j p
  simp [H, Homotopy.nullHomotopy', p]⟩

end GapLowerBoundedComplexes.Proofs
