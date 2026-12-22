import GapUnblockJB374.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB374.Proofs
open GapUnblockJB374 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ p
  exact (JBCubicalConstOf p).2.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ p
  exact (JBCubicalJoinOf p).2.2.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ p t y
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ p j
  exact Quotient.exact (HomotopyGroup.symmAt_indep (i := p.2) j p.1.2.2)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ p j
  exact Quotient.exact (HomotopyGroup.transAt_indep (i := p.1.2) j p.1.1.2.2 p.2)⟩

end GapUnblockJB374.Proofs
