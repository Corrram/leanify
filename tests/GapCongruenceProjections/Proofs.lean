import GapCongruenceProjections.Article

namespace GapCongruenceProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ c
  exact c.toSetoid.iseqv.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ c
  exact c.toSetoid.iseqv.1⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ c
  exact c.toSetoid.iseqv.1⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X _ c
  exact c.toSetoid.iseqv.1⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X _ s
  exact ⟨0,s.zero_mem⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X _ s
  exact ⟨0,s.zero_mem⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X _ s
  exact ⟨0,s.zero_mem⟩⟩

end GapCongruenceProjections.Proofs
