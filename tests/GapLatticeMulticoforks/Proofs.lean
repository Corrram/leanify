import GapLatticeMulticoforks.Article

namespace GapLatticeMulticoforks.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,x⟩
  intro I u v d
  rfl⟩

end GapLatticeMulticoforks.Proofs
