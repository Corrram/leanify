import GapConeTriangleShifts.Article

namespace GapConeTriangleShifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X, Y, f⟩
  intro n
  exact (CochainComplex.mappingCone.shiftIso f n).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X, Y, f⟩
  intro n
  exact (CochainComplex.mappingCone.shiftTriangleIso f n).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, X, Y, f⟩
  intro n
  exact (CochainComplex.mappingCone.shiftTrianglehIso f n).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, X, Y, f⟩
  exact (CochainComplex.mappingCone.rotateTrianglehIso f).hom_inv_id⟩

end GapConeTriangleShifts.Proofs
