import GapChosenGeneratorRank.Article

namespace GapChosenGeneratorRank.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ _ d
  rfl⟩

end GapChosenGeneratorRank.Proofs
