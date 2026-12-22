import GapAdjoinedTerminalDiagramSupport.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAdjoinedTerminalDiagramSupport.Proofs
open GapAdjoinedTerminalDiagramSupport Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.r
  simp [IsCardinalFiltered.exists_cardinal_directed.D₃, IsCardinalFiltered.exists_cardinal_directed.Diagram.sup, IsCardinalFiltered.exists_cardinal_directed.Diagram.single_P]⟩

end GapAdjoinedTerminalDiagramSupport.Proofs
