import GapConcreteBinaryFirstProjections.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapConcreteBinaryFirstProjections.Proofs
open GapConcreteBinaryFirstProjections Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.u
  let := S.c
  let := S.p
  let := S.h
  exact CategoryTheory.Limits.Concrete.prodEquiv_apply_fst S.X S.Y S.x⟩

end GapConcreteBinaryFirstProjections.Proofs
