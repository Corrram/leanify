import GapTransfiniteCompositionImageLegs.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTransfiniteCompositionImageLegs.Proofs
open GapTransfiniteCompositionImageLegs Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.l
  let := S.o
  let := S.s
  let := S.w
  let := S.d
  exact Category.comp_id (S.H.map (S.c.incl.app S.j))⟩

end GapTransfiniteCompositionImageLegs.Proofs
