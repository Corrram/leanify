import GapShapiroComplexComparisons.Article

namespace GapShapiroComplexComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,S,A,P,n,x⟩
  exact CategoryTheory.Iso.inv_hom_id_apply ((HomologicalComplex.eval (ModuleCat R) (ComplexShape.down ℕ) n).mapIso (groupHomology.coinvariantsTensorResProjectiveResolutionIso S A P)) x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,S,A,P,n,x⟩
  exact CategoryTheory.Iso.inv_hom_id_apply ((HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) n).mapIso (groupCohomology.linearYonedaObjResProjectiveResolutionIso P A)) x⟩

end GapShapiroComplexComparisons.Proofs
