import GapUnblockJB1418.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1418.Proofs
open GapUnblockJB1418 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact gaugeSeminormFamily_ball z.S⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  change IsOpen ((gaugeSeminormFamily ℝ E z.S).ball 0 1)
  rw [gaugeSeminormFamily_ball]
  exact z.S.coe_isOpen⟩

end GapUnblockJB1418.Proofs
