import GapBoundedTerminalLiftValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBoundedTerminalLiftValues.Proofs
open GapBoundedTerminalLiftValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact (IsCardinalFiltered.exists_cardinal_directed.Diagram.IsTerminal.ofExistsUnique (D := S.D) S.a S.b S.u S.v).hlift S.h⟩

end GapBoundedTerminalLiftValues.Proofs
