import GapEffectiveEpimorphismCoforks.Article

namespace GapEffectiveEpimorphismCoforks.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,f,⟨h⟩,s⟩
  exact (regularEpiOfKernelPair f s).w⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,f,t,⟨a⟩,h,s⟩
  exact (isColimitCoforkOfEffectiveEpi f t h).fac s WalkingParallelPair.one⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,Y,f,Z,u,v,a,⟨h⟩,s⟩
  exact (a.isColimitCoforkOfIsPullback h).fac s WalkingParallelPair.one⟩

end GapEffectiveEpimorphismCoforks.Proofs
