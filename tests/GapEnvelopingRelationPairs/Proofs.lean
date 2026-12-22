import GapEnvelopingRelationPairs.Article

namespace GapEnvelopingRelationPairs.Proofs
open Leanify.Types
open LieAlgebra

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,L,l,a,x,y⟩
  exact UniversalEnvelopingAlgebra.Rel.lie_compat x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,L,l,a,⟨i⟩,x⟩
  exact (LieModule.Weight.equivSetOfPred R L L).symm_apply_apply x⟩

end GapEnvelopingRelationPairs.Proofs
