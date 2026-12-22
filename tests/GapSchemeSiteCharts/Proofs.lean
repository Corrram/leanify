import GapSchemeSiteCharts.Article

namespace GapSchemeSiteCharts.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨S,R,f,h⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,F,a,h,U,r⟩
  exact Scheme.AffineZariskiSite.opensRange_relativeGluingData_map F a h.down r⟩

end GapSchemeSiteCharts.Proofs
