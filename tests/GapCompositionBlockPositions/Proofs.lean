import GapCompositionBlockPositions.Article

namespace GapCompositionBlockPositions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,c,j⟩
  exact c.embedding_comp_inv j⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,c,j⟩
  exact c.blocksFinEquiv.apply_symm_apply j⟩

end GapCompositionBlockPositions.Proofs
