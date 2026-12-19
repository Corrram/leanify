import GapChebyshevDegrees.Article

namespace GapChebyshevDegrees.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨h⟩,⟨k⟩,n⟩
  exact (Polynomial.Chebyshev.chebyshevTsequence R).degree_eq n⟩

end GapChebyshevDegrees.Proofs
