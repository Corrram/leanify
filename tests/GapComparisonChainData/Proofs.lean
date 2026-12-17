import GapComparisonChainData.Article

namespace GapComparisonChainData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro a b
  cases a <;> cases b <;> rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro a b h
  cases h
  cases a <;> rfl⟩

end GapComparisonChainData.Proofs
