import GapInterchangeConeMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInterchangeConeMaps.Proofs
open GapInterchangeConeMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.a
  let _ := A.b
  let _ := A.h
  exact (CategoryTheory.Limits.colimitLimitToLimitColimitCone A.G).w A.j⟩

end GapInterchangeConeMaps.Proofs
