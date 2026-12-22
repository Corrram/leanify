import GapSndTwoPForgetfulAdjunctionValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSndTwoPForgetfulAdjunctionValues.Proofs
open GapSndTwoPForgetfulAdjunctionValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro S
  exact (pointedToTwoPSndForgetCompBipointedToPointedSndAdjunction.homEquiv S.X S.Y).symm_apply_apply⟩

end GapSndTwoPForgetfulAdjunctionValues.Proofs
