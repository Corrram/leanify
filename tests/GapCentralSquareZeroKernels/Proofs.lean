import GapCentralSquareZeroKernels.Article

namespace GapCentralSquareZeroKernels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.m
  let := D.a
  let := D.b
  let := D.c
  exact congrArg (Sigma.mk D) (TrivSqZeroExt.kerIdeal_sq D.R D.M)⟩

end GapCentralSquareZeroKernels.Proofs
