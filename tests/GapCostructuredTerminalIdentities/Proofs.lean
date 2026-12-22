import GapCostructuredTerminalIdentities.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCostructuredTerminalIdentities.Proofs
open GapCostructuredTerminalIdentities Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.a
  let := S.b
  exact (CostructuredArrow.mkIdTerminal (S := S.F) (Y := S.X)).hom_ext _ _⟩

end GapCostructuredTerminalIdentities.Proofs
