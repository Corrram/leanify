import GapImagesOfRootMapAssembly.Article

namespace GapImagesOfRootMapAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.a
  let _ := D.n
  let _ := D.b
  exact congrFun D.h D.i⟩

end GapImagesOfRootMapAssembly.Proofs
