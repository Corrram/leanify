import GapGrothendieckSmallWhiskeringComparisonInverses.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGrothendieckSmallWhiskeringComparisonInverses.Proofs
open GapGrothendieckSmallWhiskeringComparisonInverses Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact (Grothendieck.mapWhiskerRightAsSmallFunctor.{0} S.α).hom_inv_id⟩

end GapGrothendieckSmallWhiskeringComparisonInverses.Proofs
