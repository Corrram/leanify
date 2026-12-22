import GapImagesOfRingInvolutionAssembly.Article

namespace GapImagesOfRingInvolutionAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  exact congrArg MulOpposite.unop (map_mul D.e D.y D.z)⟩

end GapImagesOfRingInvolutionAssembly.Proofs
