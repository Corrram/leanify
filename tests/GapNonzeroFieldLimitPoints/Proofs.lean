import GapNonzeroFieldLimitPoints.Article

namespace GapNonzeroFieldLimitPoints.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.o
  let := D.d
  let := D.e
  let := D.m
  let := D.t
  exact congrArg (Sigma.mk D) (Field.DirectLimit.mul_inv_cancel D.G (fun i j h => ⇑(D.f i j h)) D.h)⟩

end GapNonzeroFieldLimitPoints.Proofs
