import GapUnblockJB584.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB584.Proofs
open GapUnblockJB584 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p i
  exact congrArg Fin.val (AugmentedSimplexCategory.inl'_eval p.1 p.2 i)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p i
  exact congrArg Fin.val (AugmentedSimplexCategory.inr'_eval p.1 p.2 i)⟩

end GapUnblockJB584.Proofs
