import GapComplexBifunctorAssociations.Article

namespace GapComplexBifunctorAssociations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, X⟩
  classical
  intro F b d t r e Y Z h k l m u w
  exact (HomologicalComplex.mapBifunctorAssociator e X Y Z c c c).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, X⟩
  classical
  intro F b d t r e Y Z h k l m u w i j k' o q
  exact HomologicalComplex.ι_mapBifunctorAssociatorX_hom e X Y Z c c c i j k' o q⟩

end GapComplexBifunctorAssociations.Proofs
