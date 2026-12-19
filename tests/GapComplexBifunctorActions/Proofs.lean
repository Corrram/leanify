import GapComplexBifunctorActions.Article

namespace GapComplexBifunctorActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, X⟩
  classical
  intro F b d t s Y p
  exact (HomologicalComplex.mapBifunctorFlipIso X Y F c).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, X⟩
  classical
  intro F b d t p
  exact (F.map₂HomologicalComplex c c c).map_id X⟩

end GapComplexBifunctorActions.Proofs
