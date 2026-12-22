import GapNumericalData.Article

namespace GapNumericalData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro m
  exact Nat.cast_pos.mpr (@Fintype.card_pos _ m.kFin ⟨m.k₀⟩)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro m
  exact Nat.cast_pos.mpr (@Fintype.card_pos _ m.σFin ⟨m.initialState⟩)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro m
  exact Nat.cast_pos.mpr (@Fintype.card_pos _ m.ΛFin ⟨m.main⟩)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨c, x⟩ _ rfl
  cases x <;> simp [FP.Float.neg]⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro r
  cases r
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro _ rfl
  rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro _ rfl
  rfl⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro z _ _ rfl rfl
  exact Complex.UnitDisc.re_neg z⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  rintro z _ _ rfl rfl
  exact Complex.UnitClosedDisc.im_neg z⟩

end GapNumericalData.Proofs
