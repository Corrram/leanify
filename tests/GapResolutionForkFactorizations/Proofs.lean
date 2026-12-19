import GapResolutionForkFactorizations.Article

namespace GapResolutionForkFactorizations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,⟨z⟩,h,Z,P⟩
  exact P.isLimitKernelFork.fac P.kernelFork WalkingParallelPair.zero⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,⟨z⟩,h,Z,P⟩
  exact P.isColimitCokernelCofork.fac P.cokernelCofork WalkingParallelPair.one⟩

end GapResolutionForkFactorizations.Proofs
