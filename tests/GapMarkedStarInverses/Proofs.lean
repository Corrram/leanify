import GapMarkedStarInverses.Article

namespace GapMarkedStarInverses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.a
  let := D.b
  let := D.m
  let := D.n
  exact congrArg (Sigma.mk D) (StarMulEquiv.symm_apply_apply D.e D.v)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.a
  let := D.b
  let := D.m
  let := D.n
  exact congrArg (Sigma.mk D) (StarRingEquiv.symm_apply_apply D.e D.v)⟩

end GapMarkedStarInverses.Proofs
