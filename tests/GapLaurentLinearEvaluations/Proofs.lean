import GapLaurentLinearEvaluations.Article

namespace GapLaurentLinearEvaluations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.a
  let := D.l
  exact congrArg (Sigma.mk D) (map_add (LaurentPolynomial.leval D.R D.v) D.p D.q)⟩

end GapLaurentLinearEvaluations.Proofs
