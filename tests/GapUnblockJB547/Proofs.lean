import GapUnblockJB547.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB547.Proofs
open GapUnblockJB547 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro G _ _ p
  exact AddChar.circleEquivComplex.apply_symm_apply p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G _ _ p
  exact AddChar.circleEquivComplex.symm_apply_apply p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro G _ _ p
  exact congrFun (AddChar.coe_complexBasis G) p⟩

end GapUnblockJB547.Proofs
