import GapCoalgebraChoices.Article

namespace GapCoalgebraChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ X _ _ m
  exact map_zero m.counit⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ X _ _ m
  exact map_zero m.counit⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ X _ m
  exact m.counit_one⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ X _ m
  let _ := m
  exact map_zero (HopfAlgebraStruct.antipode R (A := X))⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ X _ m
  let _ := m
  exact HopfAlgebra.antipode_one (R := R) (A := X)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X _ m a b
  exact ⟨m.gcd_dvd_left a b,m.gcd_dvd_right a b⟩⟩

end GapCoalgebraChoices.Proofs
