import GapBottomSubgraphData.Article

namespace GapBottomSubgraphData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G H
  rfl⟩

end GapBottomSubgraphData.Proofs
