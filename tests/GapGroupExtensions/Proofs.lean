import GapGroupExtensions.Article

/-! # Group extensions, free products and actions -/

namespace GapGroupExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro G _ N _ S s _ u _ x rfl
  exact s.2.rightInverse_rightHom x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ N _ S T e _
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro G _ N _ S s _ u _ x rfl
  exact s.2.rightInverse_rightHom x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ N _ S T e _
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro G _ _ i j h
  exact (IsFreeGroup.basis G).injective h⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro G _ _ i j h
  exact (IsFreeAddGroup.basis G).injective h⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro G _ N ⟨H, rfl⟩ x y ⟨hx, hy⟩
  exact H.toAddSubgroup.sub_mem hx hy⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  classical
  rintro M _ I x w rfl
  exact (Monoid.CoprodI.Word.equiv (M := fun _ : I => M)).symm_apply_apply x⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro M _ I u
  exact u.2.2.toList_ne_nil⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro G _ M _ _ f a b x y ⟨rfl, rfl⟩
  exact map_mul f a b⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  rintro G _ R _ _ f a b x y ⟨rfl, rfl⟩
  exact map_add f a b⟩

end GapGroupExtensions.Proofs
