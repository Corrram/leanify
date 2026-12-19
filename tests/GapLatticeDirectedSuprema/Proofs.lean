import GapLatticeDirectedSuprema.Article

namespace GapLatticeDirectedSuprema.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,h,s,_p⟩
  rfl⟩

end GapLatticeDirectedSuprema.Proofs
