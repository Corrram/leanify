import GapMulCoproductIsomorphisms.Article

namespace GapMulCoproductIsomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ x
  exact congrArg (fun z => (⟨x.1,x.2.1,z⟩ : MulLeftAssociatedElement M)) ((MulEquiv.coprodAssoc M x.1 x.2.1).symm_apply_apply x.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ x
  exact (MulEquiv.punitCoprod M).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ x
  exact (MulEquiv.coprodPUnit M).symm_apply_apply x⟩

end GapMulCoproductIsomorphisms.Proofs
