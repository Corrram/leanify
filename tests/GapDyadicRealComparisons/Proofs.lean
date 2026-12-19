import GapDyadicRealComparisons.Article

namespace GapDyadicRealComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨a,p⟩
  exact map_add Dyadic.toRealAddMonoidHom a (Dyadic.step p)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨a,b⟩
  exact Dyadic.toRealOrderEmbedding.le_iff_le⟩

end GapDyadicRealComparisons.Proofs
