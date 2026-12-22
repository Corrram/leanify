import GapUnblockJB965.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB965.Proofs
open GapUnblockJB965 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ z
  exact TopCat.isTerminalPUnit.hom_ext _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ z
  exact CategoryTheory.Limits.initialIsInitial.hom_ext _ _⟩

end GapUnblockJB965.Proofs
