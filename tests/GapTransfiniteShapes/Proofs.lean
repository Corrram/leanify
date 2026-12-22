import GapTransfiniteShapes.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTransfiniteShapes.Proofs
open GapTransfiniteShapes Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro J C c W h
  let _ := J.lin
  let _ := J.bot
  let _ := J.succ
  let _ := J.wf
  exact h.isStableUnderTransfiniteCompositionOfShape _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro J C c W X Y f h
  exact h.1.le f h.2⟩

end GapTransfiniteShapes.Proofs
