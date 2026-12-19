import GapWhiskeredKanLiftFactorizations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapWhiskeredKanLiftFactorizations.Proofs
open GapWhiskeredKanLiftFactorizations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  exact Bicategory.LeftLift.IsKan.fac (Bicategory.LanLift.CommuteWith.isKan S.f S.g S.h) S.t⟩

end GapWhiskeredKanLiftFactorizations.Proofs
