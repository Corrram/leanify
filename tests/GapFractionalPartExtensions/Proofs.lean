import GapFractionalPartExtensions.Article

namespace GapFractionalPartExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ d
  rfl⟩

end GapFractionalPartExtensions.Proofs
