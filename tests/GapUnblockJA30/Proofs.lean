import GapUnblockJA30.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA30.Proofs
open GapUnblockJA30 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z w h; exact Complex.ext (congrArg (fun q : Quaternion ℝ => q.re) h) (congrArg (fun q : Quaternion ℝ => q.imI) h)⟩

end GapUnblockJA30.Proofs
