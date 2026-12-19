import GapImagesOfElementaryRowOperation.Article

namespace GapImagesOfElementaryRowOperation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.f
  let _ := D.d
  exact (Matrix.TransvectionStruct.mk D.i D.j D.h D.c).det⟩

end GapImagesOfElementaryRowOperation.Proofs
