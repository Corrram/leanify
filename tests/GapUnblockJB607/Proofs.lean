import GapUnblockJB607.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB607.Proofs
open GapUnblockJB607 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  exact Dilation.dist_eq z.f z.x z.y⟩

end GapUnblockJB607.Proofs
