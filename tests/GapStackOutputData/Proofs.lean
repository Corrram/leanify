import GapStackOutputData.Article

namespace GapStackOutputData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro v c rfl
  rfl⟩

end GapStackOutputData.Proofs
