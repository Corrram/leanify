import GapAbelianFactorizations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAbelianFactorizations.Proofs
open GapAbelianFactorizations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c p X Y f A _
  exact A.2.2.2.fac⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c p X Y f A _
  exact fun K => A.2.2.2.isLimitKernelFork.fac K Limits.WalkingParallelPair.zero⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c p X Y f A _
  exact fun K => A.2.2.2.isColimitCokernelCofork.fac K Limits.WalkingParallelPair.one⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c p X Y f A _
  exact fun K => A.2.2.2.imageIsKernel.fac K Limits.WalkingParallelPair.zero⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C c p X Y f A _
  exact fun K => A.2.2.2.imageIsCokernel.fac K Limits.WalkingParallelPair.one⟩

end GapAbelianFactorizations.Proofs
