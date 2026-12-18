import GapUnblockJB258.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB258.Proofs
open GapUnblockJB258 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro ⟨A, x⟩
  exact congrArg (Pointed.mk A) ((Cardinal.outMkEquiv (α := A)).apply_symm_apply x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro ⟨A, x⟩
  exact congrArg (Sigma.mk A) ((Cardinal.outMkEquiv (α := A)).symm_apply_apply x)⟩

end GapUnblockJB258.Proofs
