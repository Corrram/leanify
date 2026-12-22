import GapImagesOfIwasawaAssembly.Article

namespace GapImagesOfIwasawaAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.k D.u D.y⟩

end GapImagesOfIwasawaAssembly.Proofs
