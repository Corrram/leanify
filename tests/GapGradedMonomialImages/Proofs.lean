import GapGradedMonomialImages.Article

namespace GapGradedMonomialImages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.m
  let := D.i
  let := D.d
  exact congrArg (Sigma.mk D) (AddMonoidAlgebra.decomposeAux_single D.f D.v D.c)⟩

end GapGradedMonomialImages.Proofs
