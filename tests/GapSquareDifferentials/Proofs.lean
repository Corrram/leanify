import GapSquareDifferentials.Article

namespace GapSquareDifferentials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro b
  exact congrArg (fun y => (⟨b.1,y⟩ : SquareBottomForm)) (CommRingCat.KaehlerDifferential.map_d b.1.comm b.2)⟩

end GapSquareDifferentials.Proofs
