import GapImagesOfWittCoordinates.Article

namespace GapImagesOfWittCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.h
  exact WittVector.wittPolyProdRemainder_vars D.p (D.n + 1)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.h
  exact WittVector.remainder_vars D.p D.n⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro D
  rfl⟩

end GapImagesOfWittCoordinates.Proofs
