import GapComplexEquivalenceActions.Article

namespace GapComplexEquivalenceActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,v,a,I,c,X⟩
  intro e h
  exact ((CategoryTheory.Equivalence.mapHomologicalComplex e c).unitIso.app X).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,v,a,I,c,X⟩
  intro i
  exact ((HomologicalComplex.homologyFunctorIso V c i).app X).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V,v,a,I,c⟩
  exact HomologicalComplex.isZero_zero⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V,v,a,n,S⟩
  intro h i k
  exact h.exact' i (i+1) (i+2) rfl rfl k⟩

end GapComplexEquivalenceActions.Proofs
