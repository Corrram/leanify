import GapSheafCohomologyExactSegments.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSheafCohomologyExactSegments.Proofs
open GapSheafCohomologyExactSegments Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.h
  let := S.e
  exact CategoryTheory.Sheaf.H.longSequence_exact S.s S.n (S.n + 1) rfl⟩

end GapSheafCohomologyExactSegments.Proofs
