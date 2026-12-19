import GapAddCoproductIsomorphisms.Article

namespace GapAddCoproductIsomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ x
  exact congrArg (fun z => (⟨x.1,x.2.1,z⟩ : AddLeftAssociatedElement M)) ((AddEquiv.coprodAssoc M x.1 x.2.1).symm_apply_apply x.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ x
  exact (AddEquiv.punitCoprod M).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ x
  exact (AddEquiv.coprodPUnit M).symm_apply_apply x⟩

end GapAddCoproductIsomorphisms.Proofs
