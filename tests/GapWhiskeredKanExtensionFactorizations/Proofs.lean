import GapWhiskeredKanExtensionFactorizations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapWhiskeredKanExtensionFactorizations.Proofs
open GapWhiskeredKanExtensionFactorizations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  exact Bicategory.LeftExtension.IsKan.fac (Bicategory.Lan.CommuteWith.isKan S.f S.g S.h) S.t⟩

end GapWhiskeredKanExtensionFactorizations.Proofs
