import GapImagesOfAffineAssembly.Article

namespace GapImagesOfAffineAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.e.symm_apply_apply D.y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact D.h D.y D.z⟩

end GapImagesOfAffineAssembly.Proofs
