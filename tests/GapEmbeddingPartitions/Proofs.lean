import GapEmbeddingPartitions.Article

namespace GapEmbeddingPartitions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K, L, k, l, a, f⟩
  exact NumberField.ComplexEmbedding.disjoint_unmixedEmbeddingsOver_mixedEmbeddingsOver L f⟩

end GapEmbeddingPartitions.Proofs
