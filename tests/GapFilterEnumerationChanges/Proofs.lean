import GapFilterEnumerationChanges.Article

namespace GapFilterEnumerationChanges.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨F,e⟩
  intro s
  change s ∈ (F.ofEquiv e).toFilter ↔ ∃ n, F n ⊆ s
  rw [CFilter.mem_toFilter_sets]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨e.symm i, by simpa using h⟩
  · rintro ⟨i,h⟩
    exact ⟨e i, by simpa using h⟩⟩

end GapFilterEnumerationChanges.Proofs
