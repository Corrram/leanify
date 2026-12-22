import GapUnblockJB1954.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1954.Proofs
open GapUnblockJB1954 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact fun _ _ ha hb he => (ConvexBody.mk z.s z.hc z.hk z.hn).convex z.hx z.hy ha hb he⟩

end GapUnblockJB1954.Proofs
