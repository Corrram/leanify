import GapArrayData.Article

namespace GapArrayData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X x A rfl
  exact Nat.cast_zero⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X x p rfl
  exact Nat.cast_one⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X p i rfl m rfl
  exact (Nat.cast_lt (α := ℝ)).mpr p.2.2.isLt⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro X x p rfl
  exact True.intro⟩

end GapArrayData.Proofs
