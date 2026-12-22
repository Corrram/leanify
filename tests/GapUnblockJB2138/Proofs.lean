import GapUnblockJB2138.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2138.Proofs
open GapUnblockJB2138 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact (congrArg z.f (mul_one z.a)).trans z.hx.symm⟩

end GapUnblockJB2138.Proofs
