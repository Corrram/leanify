import GapStarProjections.Article

namespace GapStarProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ X _ _ s
  exact ⟨0,s.zero_mem⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ X _ _ _ s a b ha hb
  exact s.mul_mem ha hb⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ _ s
  exact ⟨1,s.one_mem⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X _ i a
  exact i.ringCon.refl a⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ X _ _ _ f
  exact map_mul f⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ X _ _ _ f
  exact map_mul f⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro R _ X _ _ _ f
  exact map_mul f⟩

end GapStarProjections.Proofs
