import GapInfinitePlaceWeights.Article

namespace GapInfinitePlaceWeights.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  classical
  rintro ⟨K, f, ⟨n⟩, v⟩
  exact congrArg Nat.cast (NumberField.count_multisetInfinitePlace_eq_mult v)⟩

end GapInfinitePlaceWeights.Proofs
