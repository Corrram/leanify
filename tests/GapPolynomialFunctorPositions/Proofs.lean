import GapPolynomialFunctorPositions.Article

namespace GapPolynomialFunctorPositions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,A,f⟩
  intro a
  rfl⟩

end GapPolynomialFunctorPositions.Proofs
