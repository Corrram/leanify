import GapImagesOfCoxeterAssembly.Article

namespace GapImagesOfCoxeterAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.w
  exact (CoxeterSystem.mk D.e).simple_sq D.i⟩

end GapImagesOfCoxeterAssembly.Proofs
