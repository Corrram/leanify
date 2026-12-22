import GapAbelianProjectiveResolutionSquares.Article

namespace GapAbelianProjectiveResolutionSquares.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y,f,P,Q⟩
  exact ProjectiveResolution.liftFOne_zero_comm f P Q⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,X,Y,f,P,Q⟩
  exact (ProjectiveResolution.liftFSucc P Q 0 (ProjectiveResolution.liftFZero f P Q) (ProjectiveResolution.liftFOne f P Q) (ProjectiveResolution.liftFOne_zero_comm f P Q)).2⟩

end GapAbelianProjectiveResolutionSquares.Proofs
