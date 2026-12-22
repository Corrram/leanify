import GapWalkShortening.Article

namespace GapWalkShortening.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, G, a, b, d, w⟩
  exact w.length_bypass_le_length⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X, G, a, w, d, ⟨h⟩⟩
  exact h.isCycle_cycleBypass⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X, G, a, b, w, e, ⟨h⟩⟩
  exact h.2.1⟩

end GapWalkShortening.Proofs
