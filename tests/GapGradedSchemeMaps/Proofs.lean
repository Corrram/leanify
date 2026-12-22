import GapGradedSchemeMaps.Article

namespace GapGradedSchemeMaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,g,S,B,k,f,h,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,g,S,B,k,f,h,x⟩
  let := g
  let := k
  exact (Proj.mapAffineOpenCover f h.down).covers x⟩

end GapGradedSchemeMaps.Proofs
