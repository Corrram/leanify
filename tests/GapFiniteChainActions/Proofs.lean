import GapFiniteChainActions.Article

namespace GapFiniteChainActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,S⟩
  intro f
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X
  exact PartOrd.nonemptyFiniteChainsFunctor.map_id X⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,l,b,⟨h⟩,x⟩
  classical
  exact IsSimpleOrder.orderIsoBool.symm_apply_apply x⟩

end GapFiniteChainActions.Proofs
