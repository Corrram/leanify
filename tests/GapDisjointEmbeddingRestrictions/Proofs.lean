import GapDisjointEmbeddingRestrictions.Article

namespace GapDisjointEmbeddingRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,C,x⟩
  exact ((Equiv.sumEmbeddingEquivProdEmbeddingDisjoint (α := A) (β := B) (γ := C))).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,C,x⟩
  exact ((Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted (α := A) (β := B) (γ := C))).symm_apply_apply x⟩

end GapDisjointEmbeddingRestrictions.Proofs
