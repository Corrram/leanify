import GapBoundedSingleComparisons.Article

namespace GapBoundedSingleComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨h⟩,⟨z⟩,X,Y,n,f⟩
  exact ((HomotopyCategory.Plus.singleFunctor C n).mapIso f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,⟨h⟩,⟨z⟩,X,Y,n,f⟩
  exact ((HomotopyCategory.Plus.fullyFaithfulι C).preimageIso ((HomotopyCategory.Plus.ι C).mapIso (((HomotopyCategory.Plus.singleFunctors C).functor n).mapIso f))).hom_inv_id⟩

end GapBoundedSingleComparisons.Proofs
