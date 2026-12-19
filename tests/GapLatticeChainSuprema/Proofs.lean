import GapLatticeChainSuprema.Article

namespace GapLatticeChainSuprema.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,h,c⟩
  rfl⟩

end GapLatticeChainSuprema.Proofs
