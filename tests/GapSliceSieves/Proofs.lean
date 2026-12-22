import GapSliceSieves.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSliceSieves.Proofs
open GapSliceSieves Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A h
  change (CategoryTheory.Sieve.overEquiv A.2.1) A.2.2 = ⊤
  exact (congrArg (CategoryTheory.Sieve.overEquiv A.2.1) h).trans (map_top _)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A h
  change (CategoryTheory.Presieve.overEquiv A.2.1) A.2.2 = ⊤
  exact (congrArg (CategoryTheory.Presieve.overEquiv A.2.1) h).trans (map_top _)⟩

end GapSliceSieves.Proofs
