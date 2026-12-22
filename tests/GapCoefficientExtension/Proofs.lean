import GapCoefficientExtension.Article

namespace GapCoefficientExtension.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ P x _
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ P x
  exact DFunLike.congr_fun (Algebra.Presentation.tensorModelOfHasCoeffsHom_comp (P := P.2.2) P.2.2.Core) x⟩

end GapCoefficientExtension.Proofs
