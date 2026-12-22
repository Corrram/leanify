import GapQuotientScalarSums.Article

namespace GapQuotientScalarSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.a
  let := D.m
  apply congrArg (Sigma.mk D)
  change _ = RingQuot.mkAlgHom D.R D.u (D.c • ((D.n : D.A) + (D.z : D.A)))
  rw [map_smul, map_add, map_natCast, map_intCast]
  rfl⟩

end GapQuotientScalarSums.Proofs
