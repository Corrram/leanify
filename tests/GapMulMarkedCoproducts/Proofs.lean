import GapMulMarkedCoproducts.Article

namespace GapMulMarkedCoproducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ x
  exact congrArg (fun z => (⟨x.1,x.2.1,x.2.2.1,z⟩ : MulMarkedCoproduct M)) ((MulEquiv.coprodComm M x.1).symm_apply_apply x.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ x
  exact congrArg (fun z => (⟨x.1,x.2.1,x.2.2.1,z⟩ : MulMarkedCoproduct M)) ((MulEquiv.coprodCongr x.2.1 x.2.2.1).symm_apply_apply x.2.2.2)⟩

end GapMulMarkedCoproducts.Proofs
