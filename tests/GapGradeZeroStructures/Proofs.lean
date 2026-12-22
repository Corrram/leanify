import GapGradeZeroStructures.Article

namespace GapGradeZeroStructures.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ a x y hx hy
  exact (AllHomogeneousSubmonoid a).2.mul_mem hx hy⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ a
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ a
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ a
  rfl⟩

end GapGradeZeroStructures.Proofs
