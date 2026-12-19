import GapUnblockJB358.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB358.Proofs
open GapUnblockJB358 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  exact (JBDualRangeIsoOf p).2.2.bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  exact (JBRestrictionIsoOf p).2.2.bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  exact (JBQuotientAnnihilatorOf p).2.2.bijective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ p
  exact (JBExtensionQuotientIsoOf p).2.2.bijective⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro K _ p
  exact (JBDualQuotientDistribOf p).2.2.bijective⟩

end GapUnblockJB358.Proofs
