import GapRationalFunctionValuationIdeals.Article

namespace GapRationalFunctionValuationIdeals.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,Γ,g,v,⟨a⟩,⟨b⟩,⟨h⟩⟩
  exact (RatFunc.valuationIdeal h).isPrime⟩

end GapRationalFunctionValuationIdeals.Proofs
