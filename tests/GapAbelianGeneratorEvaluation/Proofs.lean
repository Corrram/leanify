import GapAbelianGeneratorEvaluation.Article

namespace GapAbelianGeneratorEvaluation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact congrArg (Sigma.mk D) (one_zsmul D.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact congrArg (Sigma.mk D) ((uliftZMultiplesHom D.1).symm_apply_apply D.2)⟩

end GapAbelianGeneratorEvaluation.Proofs
