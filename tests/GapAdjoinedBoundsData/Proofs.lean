import GapAdjoinedBoundsData.Article

namespace GapAdjoinedBoundsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro P
  let := P.2
  exact (ExistingOrTop P.1).property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro P
  let := P.2
  exact (ExistingOrBot P.1).property⟩

end GapAdjoinedBoundsData.Proofs
