import GapDistinctMultisetData.Article

namespace GapDistinctMultisetData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X s
  classical
  ext x
  simp⟩

end GapDistinctMultisetData.Proofs
