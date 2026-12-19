import GapCofilteredLimitTests.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCofilteredLimitTests.Proofs
open GapCofilteredLimitTests Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.a
  exact (CategoryTheory.Over.isLimitConePost A.j A.h).lift_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact (CategoryTheory.Limits.Cone.isLimitCoyonedaEquiv A.t).symm_apply_apply A.h⟩

end GapCofilteredLimitTests.Proofs
