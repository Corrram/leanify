import GapLatticeConditionalBounds.Article

namespace GapLatticeConditionalBounds.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,h,s,_p⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,h,s,_p⟩
  rfl⟩

end GapLatticeConditionalBounds.Proofs
