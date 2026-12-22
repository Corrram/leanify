import GapInjectiveResolutionSquares.Article

namespace GapInjectiveResolutionSquares.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y,f,P,Q⟩
  exact InjectiveResolution.descFOne_zero_comm f P Q⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,X,Y,f,P,Q⟩
  exact (InjectiveResolution.descFSucc P Q 0 (InjectiveResolution.descFZero f P Q) (InjectiveResolution.descFOne f P Q) (InjectiveResolution.descFOne_zero_comm f P Q)).2⟩

end GapInjectiveResolutionSquares.Proofs
