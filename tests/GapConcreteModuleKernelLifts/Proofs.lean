import GapConcreteModuleKernelLifts.Article

namespace GapConcreteModuleKernelLifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,N,f,s⟩
  exact (ModuleCat.kernelIsLimit f).fac s WalkingParallelPair.zero⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,N,f,s⟩
  exact (ModuleCat.cokernelIsColimit f).fac s WalkingParallelPair.one⟩

end GapConcreteModuleKernelLifts.Proofs
