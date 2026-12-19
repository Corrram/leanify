import GapUnblockJB425.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB425.Proofs
open GapUnblockJB425 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ p
  exact congrArg (Sigma.mk p.1) (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity.symm_apply_apply p.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ p
  rfl⟩

end GapUnblockJB425.Proofs
