import GapAffineProjections.Article

namespace GapAffineProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ X _ _ f
  exact f.linear.bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ X _ _ f
  exact f.linear.bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ X _ _ f
  exact f.bijective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ X _ _ f
  exact f.bijective⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ X _ _ f
  exact map_add f⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ X _ _ f
  exact map_add f⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro R _ X _ _ f
  exact map_add f⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro R _ X _ _ f a
  exact f.map_eq_zero_of_eq ![a,a] (i := 0) (j := 1) rfl (by decide)⟩

end GapAffineProjections.Proofs
