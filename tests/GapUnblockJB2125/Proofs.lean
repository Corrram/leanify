import GapUnblockJB2125.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2125.Proofs
open GapUnblockJB2125 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact z.d.coordChange_self _ _ (z.d.mem_baseSet_at _) _⟩

end GapUnblockJB2125.Proofs
