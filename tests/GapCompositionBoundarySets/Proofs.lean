import GapCompositionBoundarySets.Article

namespace GapCompositionBoundarySets.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,c⟩
  exact c.boundary_zero⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,c⟩
  exact c.boundary_length⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨n,c⟩
  exact c.toCompositionAsSet_blocks⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨n,c⟩
  exact c.toComposition_length⟩

end GapCompositionBoundarySets.Proofs
