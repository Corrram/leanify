import GapImagesOfBinomialAssembly.Article

namespace GapImagesOfBinomialAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.r D.n⟩

end GapImagesOfBinomialAssembly.Proofs
