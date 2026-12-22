import GapQuasiCompactOpenCovers.Article

namespace GapQuasiCompactOpenCovers.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨S,U⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨S,U⟩
  infer_instance⟩

end GapQuasiCompactOpenCovers.Proofs
