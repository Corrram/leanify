import GapWitnessExtractionData.Article

namespace GapWitnessExtractionData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro a
  rfl⟩

end GapWitnessExtractionData.Proofs
