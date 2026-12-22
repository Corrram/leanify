import GapAccessibleSubcolimits.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAccessibleSubcolimits.Proofs
open GapAccessibleSubcolimits Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let := S.r
  let := S.r2
  let := S.h
  let := S.o
  exact Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit.ι_π S.k S.l S.p S.A S.i S.hi⟩

end GapAccessibleSubcolimits.Proofs
