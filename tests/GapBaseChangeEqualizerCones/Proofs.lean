import GapBaseChangeEqualizerCones.Article

namespace GapBaseChangeEqualizerCones.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,S,u,A,B,⟨w⟩,f,g⟩
  exact (CommRingCat.Under.equalizerForkTensorProdIso (S := S) f g).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,S,u,A,B,f,g⟩
  exact (CommRingCat.Under.tensorProdEqualizer (S := S) f g).condition⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,A,B,f,g⟩
  exact (CommRingCat.Under.equalizerFork'IsLimit (R := CommRingCat.of R) f g).fac _ WalkingParallelPair.zero⟩

end GapBaseChangeEqualizerCones.Proofs
