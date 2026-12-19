import GapTruncationKernelFactorizations.Article

namespace GapTruncationKernelFactorizations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,I,J,s,t,e,K,j,⟨u⟩,⟨v⟩,q⟩
  exact (HomologicalComplex.truncGE'.isLimitKernelFork K e j (s.next j) rfl rfl v).fac q WalkingParallelPair.zero⟩

end GapTruncationKernelFactorizations.Proofs
