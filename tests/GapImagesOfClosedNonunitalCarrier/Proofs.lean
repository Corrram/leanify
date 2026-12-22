import GapImagesOfClosedNonunitalCarrier.Article

namespace GapImagesOfClosedNonunitalCarrier.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.n (D.m D.y.property D.z.property)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact D.k D.y.property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.u
  let _ := D.t
  intro c
  exact D.uS c (D.k D.y.property)⟩

end GapImagesOfClosedNonunitalCarrier.Proofs
