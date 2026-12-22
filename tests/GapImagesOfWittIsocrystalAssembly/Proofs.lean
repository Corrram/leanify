import GapImagesOfWittIsocrystalAssembly.Article

namespace GapImagesOfWittIsocrystalAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.hp
  let _ := D.k
  let _ := D.c
  let _ := D.r
  let _ := D.v
  let _ := D.u
  exact D.f.toEquiv.symm_apply_apply _⟩

end GapImagesOfWittIsocrystalAssembly.Proofs
