import GapPolynomialSequenceBases.Article

namespace GapPolynomialSequenceBases.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.a
  exact congrArg (Sigma.mk D) (Polynomial.Sequence.basis_eq_self D.S D.h D.n)⟩

end GapPolynomialSequenceBases.Proofs
