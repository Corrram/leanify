import GapWithTerminalLiftComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapWithTerminalLiftComparisons.Proofs
open GapWithTerminalLiftComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  exact (WithTerminal.liftUnique S.F S.M S.u S.G S.h S.v S.w).hom_inv_id⟩

end GapWithTerminalLiftComparisons.Proofs
