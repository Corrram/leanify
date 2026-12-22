import GapImagesOfHahnSeedAssembly.Article

namespace GapImagesOfHahnSeedAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.z D.i D.d⟩

end GapImagesOfHahnSeedAssembly.Proofs
