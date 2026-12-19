import GapImagesOfSubmersiveAssembly.Article

namespace GapImagesOfSubmersiveAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h.eq_iff⟩

end GapImagesOfSubmersiveAssembly.Proofs
