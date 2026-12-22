import GapDirectedTerminalPieces.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDirectedTerminalPieces.Proofs
open GapDirectedTerminalPieces Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K S _
  let := S.regular
  exact fun i => CardinalDirectedPoset.propSet_singleton i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K S _
  let := S.regular
  exact ⟨S.poset.isColimitCocone⟩⟩

end GapDirectedTerminalPieces.Proofs
