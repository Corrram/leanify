import GapClosedSubschemeInclusions.Article

namespace GapClosedSubschemeInclusions.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,I,J,h⟩
  exact Scheme.IdealSheafData.inclusion_subschemeι h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,I,U,V,h⟩
  exact I.glueDataObjMap_glueDataObjι h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,I⟩
  change I.subschemeIso.hom ≫ I.gluedTo = I.subschemeι
  unfold Scheme.IdealSheafData.subschemeι
  rw [Scheme.Hom.copyBase_eq]⟩

end GapClosedSubschemeInclusions.Proofs
