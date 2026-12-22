import GapUnblockJB659.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB659.Proofs
open GapUnblockJB659 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  exact z.H.toHomotopy.extend_apply_of_le_zero z.ht z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact ContinuousMap.HomotopicWith.symm ⟨z.H⟩⟩

end GapUnblockJB659.Proofs
