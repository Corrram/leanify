import GapFibonacciCharacteristicPolynomials.Article

namespace GapFibonacciCharacteristicPolynomials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r⟩
  exact Real.fibRec_charPoly_eq⟩

end GapFibonacciCharacteristicPolynomials.Proofs
