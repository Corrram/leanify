import GapImagesOfPowerBasisAssembly.Article

namespace GapImagesOfPowerBasisAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.u
  change D.b.repr _ _ = _
  rw [← D.h D.i]
  simp⟩

end GapImagesOfPowerBasisAssembly.Proofs
