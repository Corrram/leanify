import GapImagesOfOrderedRingMorphism.Article

namespace GapImagesOfOrderedRingMorphism.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.s
  let _ := D.a
  let _ := D.b
  exact map_add D.f D.y D.z⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.r
  let _ := D.s
  let _ := D.a
  let _ := D.b
  exact map_mul D.f D.y D.z⟩

end GapImagesOfOrderedRingMorphism.Proofs
