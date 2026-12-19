import GapComplexTensorAssociations.Article

namespace GapComplexTensorAssociations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, m, I, n, c, t, X⟩
  classical
  intro u w Y Z h k p q b e
  exact (HomologicalComplex.associator X Y Z).hom_inv_id⟩

end GapComplexTensorAssociations.Proofs
