import GapOpenChartRepresentability.Article

namespace GapOpenChartRepresentability.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨F,I,X,f,h,i⟩
  exact Scheme.LocalRepresentability.yoneda_toGlued_yonedaGluedToSheaf (F := F) (f := f) h.down i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨F,I,X,f,h,s⟩
  have := s.down
  exact (Scheme.LocalRepresentability.yonedaIsoSheaf (F := F) (f := f) h.down).inv_hom_id⟩

end GapOpenChartRepresentability.Proofs
