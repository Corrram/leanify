import GapComplexAdicIntegers.Article

namespace GapComplexAdicIntegers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,⟨h⟩,x,y⟩
  exact (x*y).property⟩

end GapComplexAdicIntegers.Proofs
