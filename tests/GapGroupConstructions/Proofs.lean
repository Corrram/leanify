import GapGroupConstructions.Article

/-! # Open normal subgroups, free generators and transformations -/

namespace GapGroupConstructions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ _ _ U
  exact U.toOpenSubgroup.isClosed⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ _ _ U
  exact U.toOpenAddSubgroup.isClosed⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ I B i j h
  exact B.injective h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ I B i j h
  exact B.injective h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro A _ c x y ⟨hx, hy⟩
  change c (x - y) = 0
  rw [map_sub, hx, hy, sub_zero]⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro K _ V _ _ _ f x y h
  exact f.val.injective h⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro D _ G _ x g rfl
  exact RegularWreathProduct.inv_right x⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro K _ v x hv a rfl
  exact congrFun hv x.2.ofAbs⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  rintro G _ H _ f a x b ⟨e, rfl⟩
  exact e.map_add_const' x⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro G _ H _ f a b ⟨e, rfl⟩
  exact e.toEquiv.injective⟩

end GapGroupConstructions.Proofs
