import GapWeakKernelLegs.Article

namespace GapWeakKernelLegs.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,z,X,Y,f,⟨h⟩,d⟩
  exact (weakKernelIsWeakKernel f).fac d WalkingParallelPair.zero⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,z,X,Y,f,g,a,h,d⟩
  exact (Preadditive.isWeakLimitForkOfKernelFork (f := f) (g := g) h).fac d WalkingParallelPair.zero⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,z,X,Y,f,g,a,h,d⟩
  exact (Preadditive.isWeakLimitKernelForkOfFork (f := f) (g := g) h).fac d WalkingParallelPair.zero⟩

end GapWeakKernelLegs.Proofs
