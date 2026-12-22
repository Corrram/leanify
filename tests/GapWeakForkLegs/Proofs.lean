import GapWeakForkLegs.Article

namespace GapWeakForkLegs.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,f,g,a,h,d⟩
  exact (Fork.IsWeakLimit.mk a h.lift (fun u => h.fac u WalkingParallelPair.zero)).fac d WalkingParallelPair.zero⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,f,g,a,h,d⟩
  exact (Fork.IsWeakLimit.mk' a (fun u => ⟨h.lift u, h.fac u WalkingParallelPair.zero⟩)).fac d WalkingParallelPair.zero⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,Y,f,g,⟨h⟩,d⟩
  exact (weakEqualizerIsWeakEqualizer f g).fac d WalkingParallelPair.zero⟩

end GapWeakForkLegs.Proofs
