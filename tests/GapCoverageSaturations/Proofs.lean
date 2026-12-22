import GapCoverageSaturations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoverageSaturations.Proofs
open GapCoverageSaturations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  exact CategoryTheory.Coverage.saturate_iff_saturate_toPrecoverage S.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  exact CategoryTheory.Coverage.Saturate.top S.2.1⟩

end GapCoverageSaturations.Proofs
