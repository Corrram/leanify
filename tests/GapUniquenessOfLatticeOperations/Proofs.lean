import GapUniquenessOfLatticeOperations.Article

namespace GapUniquenessOfLatticeOperations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,h⟩
  intro f l r u x y
  let := h
  exact le_antisymm (le_inf (l x y) (r x y)) (u _ x y inf_le_left inf_le_right)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,h⟩
  intro f l r u x y
  let := h
  exact le_antisymm (u x y _ le_sup_left le_sup_right) (sup_le (l x y) (r x y))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,h⟩
  intro f l r u x y
  let := h
  exact le_antisymm (le_inf (l x y) (r x y)) (u _ x y inf_le_left inf_le_right)⟩

end GapUniquenessOfLatticeOperations.Proofs
