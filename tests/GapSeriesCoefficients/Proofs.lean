import GapSeriesCoefficients.Article

namespace GapSeriesCoefficients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ b
  let _ := b.1
  exact PowerSeries.binomialSeries_constantCoeff (A := R) b.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ f
  exact (PowerSeries.firstUnitCoeff f.property).ne_zero⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro K _ f h
  exact h⟩

end GapSeriesCoefficients.Proofs
