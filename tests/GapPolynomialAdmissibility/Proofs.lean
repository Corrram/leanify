import GapPolynomialAdmissibility.Article

namespace GapPolynomialAdmissibility.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨F,f,c,ε⟩
  rfl⟩

end GapPolynomialAdmissibility.Proofs
