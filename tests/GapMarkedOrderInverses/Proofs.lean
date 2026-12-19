import GapMarkedOrderInverses.Article

namespace GapMarkedOrderInverses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.a
  let := D.b
  let := D.m
  let := D.n
  exact congrArg (Sigma.mk D) (OrderMonoidIso.symm_apply_apply D.e D.v)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.a
  let := D.b
  let := D.m
  let := D.n
  exact congrArg (Sigma.mk D) (OrderAddMonoidIso.symm_apply_apply D.e D.v)⟩

end GapMarkedOrderInverses.Proofs
