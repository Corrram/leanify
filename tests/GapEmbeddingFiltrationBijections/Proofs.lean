import GapEmbeddingFiltrationBijections.Article

namespace GapEmbeddingFiltrationBijections.Proofs
open Leanify.Types
open Polynomial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,L,l,b,⟨a⟩,⟨r⟩,⟨s⟩,j⟩
  exact (Field.Emb.Cardinal.succEquiv (F := K) (E := L) j).symm_apply_apply⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,L,l,b,⟨a⟩,⟨r⟩,⟨s⟩,j⟩
  exact (Field.Emb.Cardinal.equivSucc (F := K) (E := L) j).symm_apply_apply⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K,k,L,l,b,⟨a⟩,⟨r⟩,⟨s⟩,j,⟨h⟩⟩
  exact (Field.Emb.Cardinal.equivLim (F := K) (E := L) h).symm_apply_apply⟩

end GapEmbeddingFiltrationBijections.Proofs
