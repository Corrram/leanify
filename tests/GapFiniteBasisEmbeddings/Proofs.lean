import GapFiniteBasisEmbeddings.Article

namespace GapFiniteBasisEmbeddings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ L _ _ _ i
  exact (IsNoetherian.finsetBasis F L).ne_zero i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro F _ L _ _ _ d h
  change d.1 = AlgHom.id F L at h
  exact DFunLike.congr_fun h d.2.val⟩

end GapFiniteBasisEmbeddings.Proofs
