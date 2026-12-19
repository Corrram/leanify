import GapImagesOfPositiveAssembly.Article

namespace GapImagesOfPositiveAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  let _ := D.p
  change 0 ≤ D.f D.y
  simpa only [map_zero] using D.h D.k⟩

end GapImagesOfPositiveAssembly.Proofs
