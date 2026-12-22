import GapUnblockJB134.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB134.Proofs
open GapUnblockJB134 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro i
  exact i.1.2.notMem₁ i.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro r
  exact fun _ _ h e => (JBInducedWeakOf (JBForgetStrictOf r)).2.2.2.lt h e⟩

end GapUnblockJB134.Proofs
