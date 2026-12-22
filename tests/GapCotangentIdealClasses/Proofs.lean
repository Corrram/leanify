import GapCotangentIdealClasses.Article

namespace GapCotangentIdealClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,x⟩
  exact (Ideal.cotangentEquivIdeal I).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,J,⟨h⟩,x⟩
  exact (Ideal.Cotangent.equivOfEq I J h).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,I,x,y⟩
  exact map_add (Ideal.cotangentToQuotientSquare I) x y⟩

end GapCotangentIdealClasses.Proofs
