import GapFreeReflexiveArrowImages.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFreeReflexiveArrowImages.Proofs
open GapFreeReflexiveArrowImages Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro S
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro S
  let := S.r
  exact Cat.FreeRefl.homMk_id S.X⟩

end GapFreeReflexiveArrowImages.Proofs
