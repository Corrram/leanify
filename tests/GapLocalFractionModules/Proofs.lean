import GapLocalFractionModules.Article

namespace GapLocalFractionModules.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,M,U,x⟩
  exact x.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,M,U,x⟩
  exact x.property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,U,x,y⟩
  exact (StructureSheaf.sectionsSubalgebra R U).mul_mem x.property y.property⟩

end GapLocalFractionModules.Proofs
