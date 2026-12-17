import GapUnblockJB143.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB143.Proofs
open GapUnblockJB143 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ B
  exact B.2.expansion⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ D
  exact D.proj_comp⟩

end GapUnblockJB143.Proofs
