import GapAffineDiagonalTests.Article

namespace GapAffineDiagonalTests.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, Y, ⟨ha⟩, f⟩
  exact (AlgebraicGeometry.diagonal_isAffine_iff_forall_isAffineOpen_inf f).mp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X, Y, ⟨ha⟩, f⟩
  exact (AlgebraicGeometry.quasiCompact_affineProperty_iff_quasiSeparatedSpace f).mp⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨P, ⟨hb⟩, ⟨hm⟩, S⟩
  exact AlgebraicGeometry.Scheme.overGrothendieckTopology_eq_toGrothendieck_overPretopology P S⟩

end GapAffineDiagonalTests.Proofs
