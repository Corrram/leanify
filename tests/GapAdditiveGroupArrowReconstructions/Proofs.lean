import GapAdditiveGroupArrowReconstructions.Article

namespace GapAdditiveGroupArrowReconstructions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,X,Y,f⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,X,Y,f⟩
  rfl⟩

end GapAdditiveGroupArrowReconstructions.Proofs
