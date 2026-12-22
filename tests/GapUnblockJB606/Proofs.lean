import GapUnblockJB606.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB606.Proofs
open GapUnblockJB606 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ _ I
  exact ContinuousMap.idealOfSet_ofIdeal_eq_closure I⟩

end GapUnblockJB606.Proofs
