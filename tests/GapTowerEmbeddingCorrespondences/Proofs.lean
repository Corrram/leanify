import GapTowerEmbeddingCorrespondences.Article

namespace GapTowerEmbeddingCorrespondences.Proofs
open Leanify.Types
open Polynomial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,L,l,b,E,m,c,a,⟨h⟩,⟨j⟩,x⟩
  exact (Field.embProdEmbOfIsAlgebraic K L E).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,L,l,b,E,m,c,S,⟨h⟩,⟨j⟩,x⟩
  exact (Field.embEquivOfAdjoinSplits K L E h j).symm_apply_apply x⟩

end GapTowerEmbeddingCorrespondences.Proofs
