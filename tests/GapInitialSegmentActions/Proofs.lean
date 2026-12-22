import GapInitialSegmentActions.Article

namespace GapInitialSegmentActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,r,B,s,f⟩
  intro C t g x
  exact ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,r,B,s,f⟩
  intro S h x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,r,B,s,f⟩
  intro x
  rfl⟩

end GapInitialSegmentActions.Proofs
