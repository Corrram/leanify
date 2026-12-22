import GapPresheafTensorSquares.Article

namespace GapPresheafTensorSquares.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D
  exact congrArg (Sigma.mk D) (PresheafOfModules.naturality_apply (PresheafOfModulesOfCommRing.Monoidal.tensorHom D.g D.h) D.f D.z)⟩

end GapPresheafTensorSquares.Proofs
