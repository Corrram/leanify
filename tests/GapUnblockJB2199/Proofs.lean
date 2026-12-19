import GapUnblockJB2199.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2199.Proofs
open GapUnblockJB2199 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact congrArg z.t.f (show z.a ∘ z.t.app = z.b ∘ z.t.app from funext z.h)⟩

end GapUnblockJB2199.Proofs
