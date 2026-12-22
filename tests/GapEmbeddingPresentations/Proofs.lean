import GapEmbeddingPresentations.Article

namespace GapEmbeddingPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact FiniteSelfEmbeddingEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact DisjointRangeEmbeddingEquiv.symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x
  exact SetFamilyEntryEquiv.symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro x
  exact FunctionFiberEntryEquiv.symm_apply_apply x⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro x
  exact PointOptionEntryEquiv.symm_apply_apply x⟩

end GapEmbeddingPresentations.Proofs
