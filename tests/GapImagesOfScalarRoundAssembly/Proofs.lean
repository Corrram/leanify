import GapImagesOfScalarRoundAssembly.Article

namespace GapImagesOfScalarRoundAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact ⟨D.h D.t D.y D.z, D.k D.t D.y D.z⟩⟩

end GapImagesOfScalarRoundAssembly.Proofs
