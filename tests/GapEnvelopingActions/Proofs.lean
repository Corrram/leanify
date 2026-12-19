import GapEnvelopingActions.Article

namespace GapEnvelopingActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  exact DFunLike.congr_fun (IsAzumaya.coe_tensorEquivEnd R).symm ((IsAzumaya.tensorEquivEnd R).symm x) |>.trans ((IsAzumaya.tensorEquivEnd R).apply_symm_apply x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  exact congrArg (Sigma.mk x.1) (DFunLike.congr_fun (AlgHom.mulLeftRightMatrix.comp_inv R (Fin x.1)) x.2)⟩

end GapEnvelopingActions.Proofs
