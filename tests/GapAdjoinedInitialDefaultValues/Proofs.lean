import GapAdjoinedInitialDefaultValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAdjoinedInitialDefaultValues.Proofs
open GapAdjoinedInitialDefaultValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  change ∀ f g : WithInitial.star ⟶ S.X, f = g
  intro f g
  exact Subsingleton.elim _ _⟩

end GapAdjoinedInitialDefaultValues.Proofs
