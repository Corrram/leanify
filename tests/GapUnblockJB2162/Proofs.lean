import GapUnblockJB2162.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2162.Proofs
open GapUnblockJB2162 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact z.s.toClosedSubmodule.toSubmodule.add_mem z.h z.h⟩

end GapUnblockJB2162.Proofs
