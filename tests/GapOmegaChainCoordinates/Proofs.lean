import GapOmegaChainCoordinates.Article

namespace GapOmegaChainCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,x,y⟩
  intro h c n
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,l,f⟩
  intro x h n
  exact Function.iterate_succ_apply' f n x⟩

end GapOmegaChainCoordinates.Proofs
