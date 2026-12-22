import GapExactModuleUniversalMaps.Article

namespace GapExactModuleUniversalMaps.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,N,P,f,g,⟨h⟩,⟨k⟩,s⟩
  exact (ModuleCat.isLimitKernelFork f g h k).fac s WalkingParallelPair.zero⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,N,P,f,g,⟨h⟩,⟨k⟩,s⟩
  exact (ModuleCat.isColimitCokernelCofork f g h k).fac s WalkingParallelPair.one⟩

end GapExactModuleUniversalMaps.Proofs
