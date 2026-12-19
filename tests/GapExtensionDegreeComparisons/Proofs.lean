import GapExtensionDegreeComparisons.Article

namespace GapExtensionDegreeComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  rfl⟩

end GapExtensionDegreeComparisons.Proofs
