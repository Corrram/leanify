import GapRealStarOperations.Article

namespace GapRealStarOperations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  let d := x.1
  let _ := d.ring
  let _ := d.starRing
  let _ := d.algebra
  let _ := d.compat
  exact congrArg (Sigma.mk d) (show Star.star (skewAdjointPart ℝ x.2).val = -(skewAdjointPart ℝ x.2).val from (skewAdjointPart ℝ x.2).property)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  let d := x.1
  let _ := d.ring
  let _ := d.starRing
  let _ := d.algebra
  let _ := d.compat
  exact congrArg (Sigma.mk d) (map_star (Unitary.conjStarAlgAut ℝ d.A x.2.1) x.2.2).symm⟩

end GapRealStarOperations.Proofs
