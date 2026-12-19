import GapImagesOfAddSplitSequence.Article

namespace GapImagesOfAddSplitSequence.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.n
  let _ := D.a
  let _ := D.g
  exact map_add D.s _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact D.u D.y⟩

end GapImagesOfAddSplitSequence.Proofs
