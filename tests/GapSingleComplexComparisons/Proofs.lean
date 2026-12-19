import GapSingleComplexComparisons.Article

namespace GapSingleComplexComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨h⟩,⟨z⟩,X,Y,f⟩
  exact ((((HomotopyCategory.singleFunctors C).functor 0).mapIso f)).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,⟨h⟩,⟨z⟩⟩
  exact (HomotopyCategory.singleFunctorsPostcompQuotientIso C).hom_inv_id⟩

end GapSingleComplexComparisons.Proofs
