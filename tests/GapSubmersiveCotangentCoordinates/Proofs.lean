import GapSubmersiveCotangentCoordinates.Article

namespace GapSubmersiveCotangentCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,I,J,⟨j⟩,P,x⟩
  exact (P.cotangentEquiv).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,I,J,⟨j⟩,P,x⟩
  exact (P.basisCotangent.repr).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,I,J,⟨j⟩,P,x⟩
  exact (P.basisKaehler.repr).symm_apply_apply x⟩

end GapSubmersiveCotangentCoordinates.Proofs
