import GapPowerSeriesResidueTests.Article

namespace GapPowerSeriesResidueTests.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,x⟩
  exact (PowerSeries.residueFieldOfPowerSeries (k := K)).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,J,d,x⟩
  exact MvPowerSeries.LinearTopology.mem_basis_iff⟩

end GapPowerSeriesResidueTests.Proofs
