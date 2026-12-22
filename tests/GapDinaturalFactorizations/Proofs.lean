import GapDinaturalFactorizations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDinaturalFactorizations.Proofs
open GapDinaturalFactorizations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.h
  exact CategoryTheory.Limits.end_.lift_π (F := S.F) S.f S.w S.i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let := S.h
  exact CategoryTheory.Limits.coend.ι_desc (F := S.F) S.f S.w S.i⟩

end GapDinaturalFactorizations.Proofs
