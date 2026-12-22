import GapMagmaExtensionRestrictions.Article

namespace GapMagmaExtensionRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.a
  let := D.m
  let := D.l
  exact congrArg (Sigma.mk D) ((MonoidAlgebra.liftMagma D.R (M := D.M) (A := D.A)).symm_apply_apply D.f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.r
  let := D.a
  let := D.m
  let := D.l
  exact congrArg (Sigma.mk D) ((AddMonoidAlgebra.liftMagma D.R (M := D.M) (A := D.A)).symm_apply_apply D.f)⟩

end GapMagmaExtensionRestrictions.Proofs
