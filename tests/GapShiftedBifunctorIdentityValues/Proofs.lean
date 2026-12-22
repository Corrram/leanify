import GapShiftedBifunctorIdentityValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapShiftedBifunctorIdentityValues.Proofs
open GapShiftedBifunctorIdentityValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  let := S.m
  let := S.x
  let := S.y
  let := S.z
  let := S.p
  infer_instance⟩

end GapShiftedBifunctorIdentityValues.Proofs
