import GapDistinguishedWeakKernelLifts.Article

namespace GapDistinguishedWeakKernelLifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,T,⟨h⟩,s⟩
  exact (isWeakLimitKernelForkOfDistTriangle T h).fac s WalkingParallelPair.zero⟩

end GapDistinguishedWeakKernelLifts.Proofs
