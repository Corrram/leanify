import GapGraphInclusions.Article

namespace GapGraphInclusions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, G, S, h⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, G, u, v, p, h⟩
  change (p.edges.length : ℝ) = (p.length : ℝ)
  simp⟩

end GapGraphInclusions.Proofs
