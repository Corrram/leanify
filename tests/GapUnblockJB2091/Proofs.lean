import GapUnblockJB2091.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2091.Proofs
open GapUnblockJB2091 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact (congrArg (fun a : ℝ => a • z.x) (z.b.toFun z.i).eq_one).trans (one_smul _ _)⟩

end GapUnblockJB2091.Proofs
