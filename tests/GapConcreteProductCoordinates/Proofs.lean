import GapConcreteProductCoordinates.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapConcreteProductCoordinates.Proofs
open GapConcreteProductCoordinates Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.l
  let := S.c
  let := S.h
  let := S.p
  exact Limits.Concrete.productEquiv_symm_apply_π S.F S.x S.j⟩

end GapConcreteProductCoordinates.Proofs
