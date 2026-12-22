import GapSubobjectMaps.Article

namespace GapSubobjectMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ X _ _ s
  exact ⟨0,s.zero_mem⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ X _ _ s
  exact ⟨0,s.zero_mem⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ X _ _ s
  exact ⟨0,s.zero_mem⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X _ s
  exact ⟨0,s.zero_mem⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X _ s
  exact ⟨0,s.zero_mem⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X _ s
  exact ⟨1,s.one_mem⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X _ s
  exact ⟨0,s.zero_mem⟩⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro X _ s
  exact ⟨0,s.zero_mem⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro R _ X _ _ p
  exact p.2.2.toGenerators.aeval_val_surjective⟩

end GapSubobjectMaps.Proofs
