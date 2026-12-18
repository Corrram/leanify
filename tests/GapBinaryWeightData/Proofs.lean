import GapBinaryWeightData.Article

namespace GapBinaryWeightData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro B
  exact_mod_cast List.count_le_length (a := true) (l := SignificantBits B)⟩

end GapBinaryWeightData.Proofs
