import GapReductionData.Article

namespace GapReductionData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro a b X _ _ A B rfl rfl h
  let : Inhabited X := Classical.inhabited_of_nonempty inferInstance
  exact ManyOneDegree.of_le_of.mpr h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro a b X _ _ A B rfl rfl h
  let : Inhabited X := Classical.inhabited_of_nonempty inferInstance
  exact ManyOneDegree.of_eq_of.mp h⟩

end GapReductionData.Proofs
