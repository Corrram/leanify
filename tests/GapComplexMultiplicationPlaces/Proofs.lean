import GapComplexMultiplicationPlaces.Article

namespace GapComplexMultiplicationPlaces.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,⟨h⟩,x⟩
  exact (NumberField.IsCMField.equivInfinitePlace R).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,⟨h⟩,x⟩
  exact (NumberField.IsCMField.ringOfIntegersComplexConj R).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,⟨h⟩,x,y⟩
  exact map_mul (NumberField.IsCMField.unitsMulComplexConjInv R) x y⟩

end GapComplexMultiplicationPlaces.Proofs
