import GapMarkedPartialEquivalenceData.Article

namespace GapMarkedPartialEquivalenceData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro Y p
  exact p.2.1.right_inv p.2.2.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro Y p
  exact p.2.2.property⟩

end GapMarkedPartialEquivalenceData.Proofs
