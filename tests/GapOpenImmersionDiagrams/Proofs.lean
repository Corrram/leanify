import GapOpenImmersionDiagrams.Article

namespace GapOpenImmersionDiagrams.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J, c, F, i, U, j⟩
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J, c, F, ⟨ht⟩, ⟨ho⟩, ⟨hl⟩⟩
  exact ⟨AlgebraicGeometry.Scheme.IsLocallyDirected.isColimitForgetToLocallyRingedSpace F⟩⟩

end GapOpenImmersionDiagrams.Proofs
