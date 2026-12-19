import GapMaximalPairJoinLaw.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMaximalPairJoinLaw.Proofs
open GapMaximalPairJoinLaw Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C S
  let := S.a
  exact fun h k => S.t.sup_eq_of_isMaximal h k S.n⟩

end GapMaximalPairJoinLaw.Proofs
