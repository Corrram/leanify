import GapUnblockJB397.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB397.Proofs
open GapUnblockJB397 Leanify.Types

attribute [local instance] JBTowerRingOf.ring JBTowerRingOf.alg JBTowerModule.group JBTowerModule.base JBTowerModule.ext JBTowerModule.tower

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ p
  exact (JBTowerAssocOf p).2.2.2.bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ p
  exact (JBTowerLeftOf p).2.2.2.bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ p
  exact (JBTowerRightOf p).2.2.2.bijective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ p
  exact (JBTowerCancelOf p).2.2.2.bijective⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ p
  exact (JBTowerDistributeOf p).2.2.2.bijective⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ p
  exact Submodule.toBaseChange_surjective p.1.A p.2.2⟩

end GapUnblockJB397.Proofs
