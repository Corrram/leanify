import GapWordEncodingUniqueness.Article

namespace GapWordEncodingUniqueness.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,f,g,h⟩
  intro x y e
  exact Option.some.inj ((h x).symm.trans ((congrArg g e).trans (h y)))⟩

end GapWordEncodingUniqueness.Proofs
