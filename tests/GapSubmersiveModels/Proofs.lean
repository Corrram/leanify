import GapSubmersiveModels.Article

namespace GapSubmersiveModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ x
  rfl⟩

end GapSubmersiveModels.Proofs
