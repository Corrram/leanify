import GapInjectiveComplexComparisons.Article

namespace GapInjectiveComplexComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y,f⟩
  exact ((HomotopyCategory.Plus.localizerMorphism C).functor.mapIso f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,⟨h⟩,X⟩
  exact ((CochainComplex.Plus.fibrantObjectEquivalence C).unitIso.app X).hom_inv_id⟩

end GapInjectiveComplexComparisons.Proofs
