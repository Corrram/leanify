import GapRightExtendedHomologyLimits.Article

namespace GapRightExtendedHomologyLimits.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,I,J,s,t,e,K,j,h⟩
  exact (HomologicalComplex.extend.rightHomologyData.isLimitKernelFork K e (j := j) rfl rfl rfl rfl rfl _ h.hp _ h.hι).fac _ WalkingParallelPair.zero⟩

end GapRightExtendedHomologyLimits.Proofs
