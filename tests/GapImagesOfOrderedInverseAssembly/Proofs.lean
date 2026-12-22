import GapImagesOfOrderedInverseAssembly.Article

namespace GapImagesOfOrderedInverseAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.l
  let _ := D.p
  let _ := D.b
  let _ := D.s
  let _ := D.i
  let _ := D.d
  let _ := D.z
  let _ := D.t
  exact D.h D.y (ne_of_gt D.w)⟩

end GapImagesOfOrderedInverseAssembly.Proofs
