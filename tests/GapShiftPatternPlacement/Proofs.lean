import GapShiftPatternPlacement.Article

namespace GapShiftPatternPlacement.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,v⟩
  intro w hw
  exact SymbolicDynamics.FullShift.Pattern.shift_apply_add_left_of_mem p v w hw⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro s
  exact ⟨rfl, Set.subset_univ _⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨p,v⟩
  intro w hw
  exact SymbolicDynamics.FullShift.Pattern.mulShift_apply_mul_left_of_mem p v w hw⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro s
  exact ⟨rfl, Set.subset_univ _⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨s,u⟩
  exact ⟨rfl, fun x hx => ⟨x, hx, rfl⟩⟩⟩

end GapShiftPatternPlacement.Proofs
