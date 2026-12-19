import GapImagesOfAmalgamTransversalAssembly.Article

namespace GapImagesOfAmalgamTransversalAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.n D.i D.a⟩

end GapImagesOfAmalgamTransversalAssembly.Proofs
