import GapImagesOfSpectralAssembly.Article

namespace GapImagesOfSpectralAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.c
  let _ := D.a
  exact (D.e D.r (D.r+1) D.i rfl D.h).hom_inv_id⟩

end GapImagesOfSpectralAssembly.Proofs
