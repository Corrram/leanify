import GapIndexedFilterUnions.Article

namespace GapIndexedFilterUnions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨s,t⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro t
  change (⋃ i ∈ (Set.univ : Set ℕ), t i) = _
  simp⟩

end GapIndexedFilterUnions.Proofs
