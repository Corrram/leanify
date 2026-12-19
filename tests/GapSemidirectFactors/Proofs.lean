import GapSemidirectFactors.Article

namespace GapSemidirectFactors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro N _ G _ x
  exact congrArg (fun y => (⟨x.1,y⟩ : SemidirectElementData G N)) (SemidirectProduct.inl_left_mul_inr_right x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro N _ G _ x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro N _ G _ x
  rfl⟩

end GapSemidirectFactors.Proofs
