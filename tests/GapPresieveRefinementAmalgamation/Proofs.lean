import GapPresieveRefinementAmalgamation.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPresieveRefinementAmalgamation.Proofs
open GapPresieveRefinementAmalgamation Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact S.h _ (Presieve.bindOfArrows.mk S.i (S.g S.i) Presieve.singleton.mk)⟩

end GapPresieveRefinementAmalgamation.Proofs
