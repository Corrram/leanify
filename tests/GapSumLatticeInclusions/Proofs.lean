import GapSumLatticeInclusions.Article

namespace GapSumLatticeInclusions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨m,n⟩
  exact Sum.Lex.inl_lt_inr _ _⟩

end GapSumLatticeInclusions.Proofs
