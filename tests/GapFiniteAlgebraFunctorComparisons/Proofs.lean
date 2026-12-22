import GapFiniteAlgebraFunctorComparisons.Article

namespace GapFiniteAlgebraFunctorComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A⟩
  exact ((FGAlgCat.equivUnder R).unitIso.app A).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,A,B,f⟩
  exact (FGAlgCat.fullyFaithfulUliftFunctor.{0,0,0} R).preimage_map f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,A,f⟩
  exact (CommAlgCat.isInitialSelf (R := R)).hom_ext _ _⟩

end GapFiniteAlgebraFunctorComparisons.Proofs
