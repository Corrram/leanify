import GapQuaternionCoefficients.Article

namespace GapQuaternionCoefficients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ q
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ q
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ q
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ q
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ q
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ q t
  exact (QuaternionAlgebra.equivTuple q.1 q.2.1 q.2.2.1).apply_symm_apply t⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro R _ q
  exact fun h => (Finsupp.mem_support_iff.mp h) rfl⟩

end GapQuaternionCoefficients.Proofs
