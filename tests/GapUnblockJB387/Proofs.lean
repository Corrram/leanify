import GapUnblockJB387.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB387.Proofs
open GapUnblockJB387 Leanify.Types

attribute [local instance] JBPidIdealOf.ring JBPidIdealOf.domain JBPidIdealOf.alg

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ _ _ p
  exact (JBPidSmithBasisOf p).2.2.linearIndependent⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ _ _ p
  exact (JBPidUpperSmithOf p).2.2.linearIndependent⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ _ _ p
  exact Submodule.smithNormalFormBotBasis_def p.p.p.2.2 p.full⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ _ _ p
  exact Submodule.smithNormalFormCoeffs_ne_zero p.p.p.2.2 p.full⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ _ _ p
  exact Ideal.selfBasis_def p.b p.I p.ne⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ _ _ p
  exact Ideal.smithCoeffs_ne_zero p.b p.I p.ne⟩

end GapUnblockJB387.Proofs
