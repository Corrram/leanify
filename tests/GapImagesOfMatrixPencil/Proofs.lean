import GapImagesOfMatrixPencil.Article

namespace GapImagesOfMatrixPencil.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  let _ := D.l
  let _ := D.v
  let _ := D.i
  let _ := D.j
  let _ := D.d
  let _ := D.e
  exact LinearMap.polyCharpolyAux_map_eq_toMatrix_charpoly D.f D.b D.c D.y⟩

end GapImagesOfMatrixPencil.Proofs
