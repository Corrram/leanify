import GapPrincipalFilterPresentations.Article

namespace GapPrincipalFilterPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,s⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,s⟩
  apply Filter.ext
  intro u
  change (∃ x ∈ ({s} : Set (Set A)), x ⊆ u) ↔ s ⊆ u
  simp⟩

end GapPrincipalFilterPresentations.Proofs
