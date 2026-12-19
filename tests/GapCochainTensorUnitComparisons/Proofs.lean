import GapCochainTensorUnitComparisons.Article

namespace GapCochainTensorUnitComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,m,⟨z⟩,⟨u⟩,⟨v⟩⟩
  exact (HomologicalComplex.tensorUnitIso C (.up ℤ)).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,m,⟨z⟩,⟨u⟩,⟨v⟩,⟨j⟩,⟨k⟩,⟨l⟩,⟨p⟩,⟨q⟩,⟨r⟩⟩
  exact ((HomologicalComplex.Monoidal.inducingFunctorData C (.up ℤ)).εIso).hom_inv_id⟩

end GapCochainTensorUnitComparisons.Proofs
