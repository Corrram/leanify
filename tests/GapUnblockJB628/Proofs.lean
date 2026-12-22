import GapUnblockJB628.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB628.Proofs
open GapUnblockJB628 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ A
  exact ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A.val A.property⟩

end GapUnblockJB628.Proofs
