import GapImagesOfPresentationUniversalAssembly.Article

namespace GapImagesOfPresentationUniversalAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.m
  let _ := D.r
  let _ := D.n
  let _ := D.b
  exact D.h D.s⟩

end GapImagesOfPresentationUniversalAssembly.Proofs
