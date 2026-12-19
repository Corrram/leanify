import GapImagesOfHopfAssembly.Article

namespace GapImagesOfHopfAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.b
  exact DFunLike.congr_fun (D.h.trans D.k.symm) D.y⟩

end GapImagesOfHopfAssembly.Proofs
