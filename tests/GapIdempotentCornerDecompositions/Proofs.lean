import GapIdempotentCornerDecompositions.Article

namespace GapIdempotentCornerDecompositions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,t,f,⟨h⟩,x⟩
  exact (CompleteOrthogonalIdempotents.ringEquivOfComm h).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,t,f,⟨h⟩,⟨c⟩,x⟩
  exact (CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral h c).symm_apply_apply x⟩

end GapIdempotentCornerDecompositions.Proofs
