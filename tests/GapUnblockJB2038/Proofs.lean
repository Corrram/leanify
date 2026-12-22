import GapUnblockJB2038.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2038.Proofs
open GapUnblockJB2038 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact ⟨z.h.preimage (continuous_const.add continuous_id),z.h.preimage (continuous_const.add continuous_id)⟩⟩

end GapUnblockJB2038.Proofs
