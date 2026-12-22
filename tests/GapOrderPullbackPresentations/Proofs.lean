import GapOrderPullbackPresentations.Article

namespace GapOrderPullbackPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,h,B,e⟩
  intro x y
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,h,B,e⟩
  intro x y z
  rfl⟩

end GapOrderPullbackPresentations.Proofs
