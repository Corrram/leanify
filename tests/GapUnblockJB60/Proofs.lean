import GapUnblockJB60.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB60.Proofs
open GapUnblockJB60 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ X R _ F s _ h
  exact CategoryTheory.Presieve.is_compatible_of_exists_amalgamation s.2.2 h⟩

end GapUnblockJB60.Proofs
