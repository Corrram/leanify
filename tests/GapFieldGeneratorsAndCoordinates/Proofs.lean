import GapFieldGeneratorsAndCoordinates.Article

namespace GapFieldGeneratorsAndCoordinates.Proofs
open Leanify.Types
open Polynomial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,L,l,b,S⟩
  exact IntermediateField.gi.gc.l_u_le S⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,L,l,b,⟨a⟩,⟨b₁⟩,x⟩
  exact ((Field.powerBasisOfFiniteOfSeparable K L).basis.repr).symm_apply_apply x⟩

end GapFieldGeneratorsAndCoordinates.Proofs
