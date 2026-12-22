import GapCentroidScalarFormulas.Article

namespace GapCentroidScalarFormulas.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.a
  let := D.m
  let := D.t
  let := D.c
  exact congrArg (Sigma.mk D) (CentroidHom.copy_eq (Module.toCentroidHom (α := D.A) D.z) D.f D.h)⟩

end GapCentroidScalarFormulas.Proofs
