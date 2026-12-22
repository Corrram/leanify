import GapValuativeCompositesData.Article

namespace GapValuativeCompositesData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  dsimp only
  rw [D.2.2.2.commSq.w]⟩

end GapValuativeCompositesData.Proofs
