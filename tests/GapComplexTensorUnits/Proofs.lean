import GapComplexTensorUnits.Article

namespace GapComplexTensorUnits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, m, I, n, c, t, X⟩
  classical
  intro u w z
  exact ⟨(HomologicalComplex.leftUnitor X).hom_inv_id, (HomologicalComplex.leftUnitor' X).hom_inv_id⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, m, I, n, c, t, X⟩
  classical
  intro u w z
  exact ⟨(HomologicalComplex.rightUnitor X).hom_inv_id, (HomologicalComplex.rightUnitor' X).hom_inv_id⟩⟩

end GapComplexTensorUnits.Proofs
