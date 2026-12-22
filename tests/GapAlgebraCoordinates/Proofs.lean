import GapAlgebraCoordinates.Article

namespace GapAlgebraCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ X _ _ b
  exact b.basis.linearIndependent⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ X _ _ p
  exact p.2.2.aeval_val_relation⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ q x h
  subst x
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ q x h
  subst x
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ q x h
  subst x
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ q x h
  subst x
  rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro R _ q p h
  subst p
  exact congrArg (fun z => QuadraticAlgebra.re z) (star_star q.2.2)⟩

end GapAlgebraCoordinates.Proofs
