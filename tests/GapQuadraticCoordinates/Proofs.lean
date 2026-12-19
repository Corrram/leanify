import GapQuadraticCoordinates.Article

namespace GapQuadraticCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ a b
  exact congrArg (fun z : QuadraticAlgebra R a b => (⟨a,b,z⟩ : QuadraticElementData R)) (QuadraticAlgebra.basis_apply_one (a := a) (b := b))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ a b r
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ z
  exact QuadraticAlgebra.norm_star z.2.2⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ z
  exact QuadraticAlgebra.trace_star z.2.2⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ a b p
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ q h
  exact h⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro R _ q h
  exact h⟩

end GapQuadraticCoordinates.Proofs
