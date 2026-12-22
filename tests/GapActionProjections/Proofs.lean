import GapActionProjections.Article

namespace GapActionProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ X _ _ f
  exact map_zero f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ X _ _ f
  exact map_zero f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ f
  exact map_zero f⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X _ f
  exact map_zero f⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X _ _ f
  exact f.bijective⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X _ p
  rfl⟩

end GapActionProjections.Proofs
