import GapImagesOfHomogeneousModuleAssembly.Article

namespace GapImagesOfHomogeneousModuleAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.m
  let _ := D.b
  let _ := D.u
  let _ := D.d
  let _ := D.v
  exact D.h D.i D.t⟩

end GapImagesOfHomogeneousModuleAssembly.Proofs
