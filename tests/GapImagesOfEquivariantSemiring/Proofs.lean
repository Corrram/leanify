import GapImagesOfEquivariantSemiring.Article

namespace GapImagesOfEquivariantSemiring.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.g
  let _ := D.hG
  let _ := D.r
  let _ := D.s
  let _ := D.a
  let _ := D.b
  exact D.h D.t (D.y * D.z)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.g
  let _ := D.hG
  let _ := D.r
  let _ := D.s
  let _ := D.a
  let _ := D.b
  exact D.h D.t (D.y + D.z)⟩

end GapImagesOfEquivariantSemiring.Proofs
