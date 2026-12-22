import GapImagesOfLieExtensionAssembly.Article

namespace GapImagesOfLieExtensionAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.n
  let _ := D.l
  let _ := D.m
  let _ := D.u
  let _ := D.v
  let _ := D.w
  exact (LieAlgebra.Extension.mk D.L D.l D.v D.i D.p D.h).proj_incl D.y⟩

end GapImagesOfLieExtensionAssembly.Proofs
