import GapPullbackDiagonals.Article

namespace GapPullbackDiagonals.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,g⟩
  exact preimage_map_fst_pullbackDiagonal⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,g⟩
  exact g.injective.preimage_pullbackDiagonal⟩

end GapPullbackDiagonals.Proofs
