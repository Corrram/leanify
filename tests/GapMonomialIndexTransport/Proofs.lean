import GapMonomialIndexTransport.Article

namespace GapMonomialIndexTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.m
  exact congrArg (Sigma.mk D) (MonoidAlgebra.domCongr_single (R := D.R) (A := D.R) D.e D.v D.c)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.r
  let := D.m
  exact congrArg (Sigma.mk D) (AddMonoidAlgebra.domCongr_single (R := D.R) (A := D.R) D.e D.v D.c)⟩

end GapMonomialIndexTransport.Proofs
