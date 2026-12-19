import GapOrderedMulticoforks.Article

namespace GapOrderedMulticoforks.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,T,t,I,h,s,i⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,T,t,I,h,⟨s,u⟩,v,i⟩
  exact (Multicofork.isColimitToLinearOrder s u h).fac v (.right i)⟩

end GapOrderedMulticoforks.Proofs
