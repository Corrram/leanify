import GapImagesOfRootFormAssembly.Article

namespace GapImagesOfRootFormAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.o D.i D.y D.z⟩

end GapImagesOfRootFormAssembly.Proofs
