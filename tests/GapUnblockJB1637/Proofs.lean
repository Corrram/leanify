import GapUnblockJB1637.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1637.Proofs
open GapUnblockJB1637 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact fun f => (SSet.isInitialOfNotNonempty z.h).hom_ext _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact SSet.isTerminalHoFunctorDeltaZero.hom_ext _ _⟩

end GapUnblockJB1637.Proofs
