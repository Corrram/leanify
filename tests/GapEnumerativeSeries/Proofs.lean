import GapEnumerativeSeries.Article

namespace GapEnumerativeSeries.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro n
  exact PowerSeries.catalanSeries_coeff n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro n
  exact PowerSeries.coeff_largeSchroderSeries n⟩

end GapEnumerativeSeries.Proofs
