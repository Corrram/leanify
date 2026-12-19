import GapInitialSegmentAlternatives.Article

namespace GapInitialSegmentAlternatives.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,r,B,s,f⟩
  intro w x
  unfold InitialSeg.principalSumRelIso
  split <;> rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,r,B,s,b⟩
  intro e h
  exact ⟨rfl,rfl⟩⟩

end GapInitialSegmentAlternatives.Proofs
