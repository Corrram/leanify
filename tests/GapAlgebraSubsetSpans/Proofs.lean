import GapAlgebraSubsetSpans.Article

namespace GapAlgebraSubsetSpans.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.a
  let := D.m
  exact congrArg (Sigma.mk D) (map_mul (Submodule.span.ringHom (R := D.R) (A := D.A)) D.U D.V)⟩

end GapAlgebraSubsetSpans.Proofs
