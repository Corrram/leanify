import GapLexicographicUnitProducts.Article

namespace GapLexicographicUnitProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.1.g
  let := D.1.h
  exact congrArg (Sigma.mk D.1) (DFunLike.congr_fun (LinearOrderedCommGroupWithZero.fst_comp_inl D.1.G D.1.H) D.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.1.g
  exact congrArg (Sigma.mk D.1) (OrderIso.withZeroUnits.apply_symm_apply D.2)⟩

end GapLexicographicUnitProducts.Proofs
