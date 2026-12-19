import GapUnblockJB2177.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2177.Proofs
open GapUnblockJB2177 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact @CStarModule.norm_eq_sqrt_norm_inner_self ℂ ℂ _ _ _ _ _ _ _ _ _ z.p (z.g z.x)⟩

end GapUnblockJB2177.Proofs
