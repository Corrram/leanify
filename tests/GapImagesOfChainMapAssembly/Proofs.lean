import GapImagesOfChainMapAssembly.Article

namespace GapImagesOfChainMapAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.i D.j D.t⟩

end GapImagesOfChainMapAssembly.Proofs
