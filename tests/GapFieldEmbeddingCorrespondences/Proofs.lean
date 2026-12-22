import GapFieldEmbeddingCorrespondences.Article

namespace GapFieldEmbeddingCorrespondences.Proofs
open Leanify.Types
open Polynomial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,L,l,b,E,m,c,e,x⟩
  exact (Field.embEquivOfEquiv K L E e).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,L,l,b,E,m,c,⟨h⟩,⟨j⟩,x⟩
  exact (Field.embEquivOfIsAlgClosed K L E).symm_apply_apply x⟩

end GapFieldEmbeddingCorrespondences.Proofs
