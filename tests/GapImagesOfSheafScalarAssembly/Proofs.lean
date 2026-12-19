import GapImagesOfSheafScalarAssembly.Article

namespace GapImagesOfSheafScalarAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.f D.s D.k D.u D.t⟩

end GapImagesOfSheafScalarAssembly.Proofs
