import GapImagesOfDegreeShiftAssembly.Article

namespace GapImagesOfDegreeShiftAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  change D.q - D.p = D.n
  rw [← D.h, add_sub_cancel_left]⟩

end GapImagesOfDegreeShiftAssembly.Proofs
