import GapUnblockJB1998.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1998.Proofs
open GapUnblockJB1998 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact congrArg (fun r : ℝ => r • z.x) (norm_mul z.z z.z)⟩

end GapUnblockJB1998.Proofs
