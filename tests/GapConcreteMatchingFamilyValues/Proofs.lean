import GapConcreteMatchingFamilyValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapConcreteMatchingFamilyValues.Proofs
open GapConcreteMatchingFamilyValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact Meq.mk_apply (P := S.P) S.R S.x S.i⟩

end GapConcreteMatchingFamilyValues.Proofs
