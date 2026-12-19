import GapUnblockJB395.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB395.Proofs
open GapUnblockJB395 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ p
  exact (JBModulePiLeftOf p).2.2.bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ p
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ p
  exact (JBModulePiRightOf p).2.2.bijective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ p
  rfl⟩

end GapUnblockJB395.Proofs
