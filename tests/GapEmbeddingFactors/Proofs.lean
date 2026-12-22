import GapEmbeddingFactors.Article

namespace GapEmbeddingFactors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro F _ E ⟨e,f⟩ _ x _ rfl
  let _ := e.fieldE
  let _ := e.algebra
  let _ := e.rankInf
  let _ := e.algebraic
  let _ := e.separable
  exact congrArg (Sigma.mk e) ((Field.Emb.Cardinal.embEquivPi (F := F) (E := e.E)).symm_apply_apply f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro F _ E f _ g h
  have inv : Function.LeftInverse (CoordinatesToEmbedding (F := F)) EmbeddingToCoordinates := by
    rintro ⟨e,y⟩
    let _ := e.fieldE
    let _ := e.algebra
    let _ := e.rankInf
    let _ := e.algebraic
    let _ := e.separable
    exact congrArg (Sigma.mk e) ((Field.Emb.Cardinal.embEquivPi (F := F) (E := e.E)).symm_apply_apply y)
  exact inv.injective h⟩

end GapEmbeddingFactors.Proofs
