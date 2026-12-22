import GapImagesOfBialgebraCounitAssembly.Article

namespace GapImagesOfBialgebraCounitAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.s
  let _ := D.a
  let _ := D.c
  exact LinearMap.congr_fun₂ D.k D.y D.z⟩

end GapImagesOfBialgebraCounitAssembly.Proofs
