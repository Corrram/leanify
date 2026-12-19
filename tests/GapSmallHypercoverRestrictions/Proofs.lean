import GapSmallHypercoverRestrictions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSmallHypercoverRestrictions.Proofs
open GapSmallHypercoverRestrictions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S h
  let _ := h
  exact CategoryTheory.Precoverage.ZeroHypercover.Small.exists_restrictIndex_mem S.2.2⟩

end GapSmallHypercoverRestrictions.Proofs
