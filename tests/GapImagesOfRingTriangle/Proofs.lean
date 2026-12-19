import GapImagesOfRingTriangle.Article

namespace GapImagesOfRingTriangle.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.b
  let _ := D.c
  constructor
  · intro H
    exact ⟨congrArg RingHom.toMonoidHom H.comp_eq⟩
  · intro H
    exact ⟨RingHom.ext fun y => DFunLike.congr_fun H.comp_eq y⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.a
  let _ := D.b
  let _ := D.c
  exact ⟨fun h => h.is_surjective, fun h => ⟨h⟩⟩⟩

end GapImagesOfRingTriangle.Proofs
