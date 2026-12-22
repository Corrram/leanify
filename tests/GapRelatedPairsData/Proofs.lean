import GapRelatedPairsData.Article

namespace GapRelatedPairsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X p
  rfl⟩

end GapRelatedPairsData.Proofs
