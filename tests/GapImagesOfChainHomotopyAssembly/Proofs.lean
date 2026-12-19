import GapImagesOfChainHomotopyAssembly.Article

namespace GapImagesOfChainHomotopyAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.c
  let _ := D.a
  exact D.z D.i D.j D.t⟩

end GapImagesOfChainHomotopyAssembly.Proofs
