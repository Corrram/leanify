import GapComparisonStrengths.Article

namespace GapComparisonStrengths.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro s
  cases s <;> exact ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro s
  cases s; exact ⟨rfl,rfl⟩⟩

end GapComparisonStrengths.Proofs
