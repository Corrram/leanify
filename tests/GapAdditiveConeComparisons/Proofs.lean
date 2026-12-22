import GapAdditiveConeComparisons.Article

namespace GapAdditiveConeComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X, Y, f⟩
  intro F h n
  exact (CochainComplex.mappingCone.mapHomologicalComplexXIso f F n).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X, Y, f⟩
  intro F h
  exact (CochainComplex.mappingCone.mapHomologicalComplexIso f F).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, X, Y, f⟩
  intro F h
  exact (CochainComplex.mappingCone.mapTriangleIso f F).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, X, Y, f⟩
  intro F h
  exact (CochainComplex.mappingCone.mapTrianglehIso f F).hom_inv_id⟩

end GapAdditiveConeComparisons.Proofs
