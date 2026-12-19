import GapSchemeImageMaps.Article

namespace GapSchemeImageMaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f⟩
  exact f.toImage_imageι⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f⟩
  apply (cancel_mono f.imageι).mp
  exact f.toImageAux_spec.trans f.toImage_imageι.symm⟩

end GapSchemeImageMaps.Proofs
