import GapComparisonSignsData.Article

namespace GapComparisonSignsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro a b
  cases a <;> cases b <;> decide⟩

end GapComparisonSignsData.Proofs
